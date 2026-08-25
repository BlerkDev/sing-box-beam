//go:build with_utls

package tls

import (
	"bytes"
	"context"
	"crypto/aes"
	"crypto/cipher"
	"crypto/ecdh"
	"crypto/ed25519"
	"crypto/hmac"
	"crypto/sha256"
	"crypto/sha512"
	"crypto/tls"
	"crypto/x509"
	"encoding/base64"
	"encoding/binary"
	"encoding/hex"
	"fmt"
	"io"
	mRand "math/rand"
	"net"
	"net/http"
	"os"
	"reflect"
	"strconv"
	"strings"
	"time"
	"unsafe"

	"github.com/sagernet/sing-box/adapter"
	C "github.com/sagernet/sing-box/constant"
	"github.com/sagernet/sing-box/option"
	"github.com/sagernet/sing/common"
	"github.com/sagernet/sing/common/debug"
	E "github.com/sagernet/sing/common/exceptions"
	"github.com/sagernet/sing/common/logger"
	"github.com/sagernet/sing/common/ntp"
	aTLS "github.com/sagernet/sing/common/tls"

	utls "github.com/metacubex/utls"
	"golang.org/x/crypto/hkdf"
	"golang.org/x/net/http2"
)

var _ ConfigCompat = (*RealityClientConfig)(nil)

type RealityClientConfig struct {
	ctx       context.Context
	logger    logger.ContextLogger
	uClient   *UTLSClientConfig
	publicKey []byte
	shortID   [8]byte
}

func NewRealityClient(ctx context.Context, logger logger.ContextLogger, serverAddress string, options option.OutboundTLSOptions) (Config, error) {
	if options.UTLS == nil || !options.UTLS.Enabled {
		return nil, E.New("uTLS is required by reality client")
	}

	uClient, err := NewUTLSClient(ctx, logger, serverAddress, options)
	if err != nil {
		return nil, err
	}

	publicKey, err := base64.RawURLEncoding.DecodeString(options.Reality.PublicKey)
	if err != nil {
		return nil, E.Cause(err, "decode public_key")
	}
	if len(publicKey) != 32 {
		return nil, E.New("invalid public_key")
	}
	var shortID [8]byte
	decodedLen, err := hex.Decode(shortID[:], []byte(options.Reality.ShortID))
	if err != nil {
		return nil, E.Cause(err, "decode short_id")
	}
	if decodedLen > 8 {
		return nil, E.New("invalid short_id")
	}

	var config Config = &RealityClientConfig{ctx, logger, uClient.(*UTLSClientConfig), publicKey, shortID}
	if options.KernelRx || options.KernelTx {
		if !C.IsLinux {
			return nil, E.New("kTLS is only supported on Linux")
		}
		config = &KTLSClientConfig{
			Config:   config,
			logger:   logger,
			kernelTx: options.KernelTx,
			kernelRx: options.KernelRx,
		}
	}
	return config, nil
}

func (e *RealityClientConfig) ServerName() string {
	return e.uClient.ServerName()
}

func (e *RealityClientConfig) SetServerName(serverName string) {
	e.uClient.SetServerName(serverName)
}

func (e *RealityClientConfig) NextProtos() []string {
	return e.uClient.NextProtos()
}

func (e *RealityClientConfig) SetNextProtos(nextProto []string) {
	e.uClient.SetNextProtos(nextProto)
}

func (e *RealityClientConfig) STDConfig() (*STDConfig, error) {
	return nil, E.New("unsupported usage for reality")
}

func (e *RealityClientConfig) Client(conn net.Conn) (Conn, error) {
	return ClientHandshake(context.Background(), conn, e)
}

func (e *RealityClientConfig) ClientHandshake(ctx context.Context, conn net.Conn) (aTLS.Conn, error) {
	verifier := &realityVerifier{
		serverName: e.uClient.ServerName(),
	}
	uConfig := e.uClient.config.Clone()
	uConfig.InsecureSkipVerify = true
	uConfig.SessionTicketsDisabled = true
	uConfig.VerifyPeerCertificate = verifier.VerifyPeerCertificate
	uConn := utls.UClient(conn, uConfig, e.uClient.id)
	verifier.UConn = uConn
	err := uConn.BuildHandshakeState()
	if err != nil {
		return nil, err
	}
	// BEAM: вырезать из ClientHello гибридную группу X25519MLKEM768 обязательно,
	// это не косметика апстрима. authKey для REALITY считается из
	// HandshakeState.State13.KeyShareKeys.Ecdhe, а metacubex/utls, в отличие от
	// stdlib, генерирует для гибридного keyshare ОТДЕЛЬНЫЙ x25519-ключ
	// (KeyShareKeys.MlkemEcdhe, см. u_parrots.go и key_schedule.go: "seperate
	// ecdhe key for pq keyshare in line with Chrome"). Если гибрид оставить,
	// сервер, выбравший X25519MLKEM768, возьмёт из keyshare публичную часть
	// MlkemEcdhe, а мы посчитаем authKey по Ecdhe — ключи не сойдутся, сервер не
	// признает нас REALITY-клиентом и уйдёт в fallback на dest. Клиент получит
	// "reality verification failed" на КАЖДОМ соединении, а браузер — RST.
	for _, extension := range uConn.Extensions {
		if ce, ok := extension.(*utls.SupportedCurvesExtension); ok {
			ce.Curves = common.Filter(ce.Curves, func(curveID utls.CurveID) bool {
				return curveID != utls.X25519MLKEM768
			})
		}
		if ks, ok := extension.(*utls.KeyShareExtension); ok {
			ks.KeyShares = common.Filter(ks.KeyShares, func(share utls.KeyShare) bool {
				return share.Group != utls.X25519MLKEM768
			})
		}
	}
	err = uConn.BuildHandshakeState()
	if err != nil {
		return nil, err
	}

	if len(uConfig.NextProtos) > 0 {
		for _, extension := range uConn.Extensions {
			if alpnExtension, isALPN := extension.(*utls.ALPNExtension); isALPN {
				alpnExtension.AlpnProtocols = uConfig.NextProtos
				break
			}
		}
	}

	hello := uConn.HandshakeState.Hello
	hello.SessionId = make([]byte, 32)
	copy(hello.Raw[39:], hello.SessionId)

	var nowTime time.Time
	if uConfig.Time != nil {
		nowTime = uConfig.Time()
	} else {
		nowTime = time.Now()
	}
	binary.BigEndian.PutUint64(hello.SessionId, uint64(nowTime.Unix()))

	// BEAM: апстрим вшивает здесь версию клиента 1.8.1 и не менял её с тех пор,
	// как завезли REALITY. REALITY-сервер сверяет эти три байта с
	// minClientVer/maxClientVer (см. metacubex/utls/reality.go, условие перед
	// hs.c.conn = conn), и если провайдер поднял minClientVer — любой sing-box
	// отваливается с "reality verification failed" на КАЖДОМ соединении, тогда как
	// Xray с тем же сервером работает: он отдаёт свою реальную версию (25.x).
	// Представляемся актуальным Xray, чтобы проходить такую фильтрацию.
	// BEAM: конкретную версию можно переопределить без пересборки, не трогая код:
	// BEAM_REALITY_CLIENT_VER=26.7.28 (см. realityClientVer).
	clientVer := realityClientVer()
	hello.SessionId[0] = clientVer[0]
	hello.SessionId[1] = clientVer[1]
	hello.SessionId[2] = clientVer[2]
	hello.SessionId[3] = 0
	// BEAM: метку времени берём из uConfig.Time (NTP-коррекция sing-box), а не из
	// time.Now(): REALITY-сервер сверяет её с maxTimeDiff, и при сбитых локальных
	// часах получаем ровно то же "reality verification failed".
	binary.BigEndian.PutUint32(hello.SessionId[4:], uint32(nowTime.Unix()))
	copy(hello.SessionId[8:], e.shortID[:])
	if realityDebugEnabled() {
		e.logf(ctx, "REALITY BEAM: clientVer=%d.%d.%d sessionId[:16]=%v", clientVer[0], clientVer[1], clientVer[2], hello.SessionId[:16])
	}
	publicKey, err := ecdh.X25519().NewPublicKey(e.publicKey)
	if err != nil {
		return nil, err
	}
	keyShareKeys := uConn.HandshakeState.State13.KeyShareKeys
	if keyShareKeys == nil {
		return nil, E.New("nil KeyShareKeys")
	}
	ecdheKey := keyShareKeys.Ecdhe
	if ecdheKey == nil {
		return nil, E.New("nil ecdheKey")
	}
	authKey, err := ecdheKey.ECDH(publicKey)
	if err != nil {
		return nil, err
	}
	if authKey == nil {
		return nil, E.New("nil auth_key")
	}
	verifier.authKey = authKey
	_, err = hkdf.New(sha256.New, authKey, hello.Random[:20], []byte("REALITY")).Read(authKey)
	if err != nil {
		return nil, err
	}
	aesBlock, _ := aes.NewCipher(authKey)
	aesGcmCipher, _ := cipher.NewGCM(aesBlock)
	aesGcmCipher.Seal(hello.SessionId[:0], hello.Random[20:], hello.SessionId[:16], hello.Raw)
	copy(hello.Raw[39:], hello.SessionId)
	if realityDebugEnabled() {
		e.logf(ctx, "REALITY BEAM: sessionId=%v authKey=%v helloLen=%d", hello.SessionId, authKey, len(hello.Raw))
	}

	// BEAM: таймаут рукопожатия задаёт вызывающий (ClientHandshake в client.go уже
	// ограничивает его C.TCPTimeout). Своего, более короткого, здесь быть не
	// должно: на медленном канале он обрывал бы совершенно нормальные соединения.
	err = uConn.HandshakeContext(ctx)
	if err != nil {
		return nil, err
	}

	if realityDebugEnabled() {
		e.logf(ctx, "REALITY BEAM: verified=%v", verifier.verified)
	}

	if !verifier.verified {
		// BEAM: апстрим отдаёт одно слово "reality verification failed" сразу на
		// несколько разных причин. Полученный сертификат различает главное:
		// ed25519-ключ без цепочки — сервер нас узнал, но не сошёлся authKey;
		// настоящий CA-серт подставного сайта — сервер не счёл нас
		// REALITY-клиентом и ушёл в fallback на dest.
		if realityDebugEnabled() {
			if certs := uConn.ConnectionState().PeerCertificates; len(certs) > 0 {
				e.logf(ctx, "REALITY BEAM: certs=%d certBytes=%d leafSubject=%q leafIssuer=%q dns=%v pubKey=%T",
					len(certs), verifier.certBytes, certs[0].Subject.String(), certs[0].Issuer.String(),
					certs[0].DNSNames, certs[0].PublicKey)
				if verifier.certBytes > 8192 {
					e.logf(ctx, "REALITY BEAM: сертификаты донора весят %d байт (> 8192) — похоже на Xray issue #6356", verifier.certBytes)
				}
			} else {
				e.logf(ctx, "REALITY BEAM: сервер не прислал ни одного сертификата")
			}
			e.logf(ctx, "REALITY BEAM: serverName=%s shortID=%x clientTime=%s clientVer=%d.%d.%d",
				e.uClient.ServerName(), e.shortID[:], nowTime.Format(time.RFC3339),
				clientVer[0], clientVer[1], clientVer[2])
		}
		// BEAM: маскировочный запрос к настоящему донору стоит дорого — это
		// отдельный HTTP/2-запрос по уже поднятому соединению. Если сервер
		// отказывает всем соединениям подряд, безусловный "go" из апстрима даёт
		// лавину запросов с одного IP и гору висящих горутин, поэтому их число
		// ограничено realityFallbackParallel.
		if acquireRealityFallbackSlot() {
			go func() {
				defer releaseRealityFallbackSlot()
				realityClientFallback(e.ctx, uConn, e.uClient.ServerName(), e.uClient.id)
			}()
		} else {
			// Соединение закрывал сам фолбэк. Если мы его не запускаем, закрыть
			// нужно здесь, иначе утечёт настоящий сокет.
			uConn.Close()
		}
		return nil, E.New("reality verification failed")
	}

	return &realityClientConnWrapper{uConn}, nil
}

// BEAM: версия клиента, которую мы объявляем в session id (три байта
// sessionId[0:3]). Именно из-за неё sing-box работает с sing-box-сервером и
// падает с "reality verification failed" на сервере Xray:
//
//   - в sing-box серверная REALITY версию клиента не проверяет ВООБЩЕ: в
//     option/tls.go у InboundRealityOptions есть только max_time_difference,
//     опции min_client_ver/max_client_ver там нет. Поэтому апстримовые 1.8.1
//     проходят;
//   - в Xray проверка есть, и она включена ПО УМОЛЧАНИЮ: minClientVer по
//     документации (xtls.github.io/config/transports/reality) по умолчанию
//     равен 26.3.27. Ни remnawave, ни marzban, ни 3x-ui это поле в конфиге
//     обычно не выставляют, то есть на любом свежем Xray порог 26.3.27
//     действует сам собой. Клиент, объявивший версию ниже, для сервера просто
//     не REALITY-клиент: сервер уходит в fallback на подставной сайт, отдаёт
//     его настоящий сертификат, и мы получаем "reality verification failed" на
//     каждом соединении.
//
// Поэтому дефолт должен быть НЕ НИЖЕ 26.3.27. Ставим 26.7.28: порог проходит с
// запасом, а верхней границы у Xray по умолчанию нет (maxClientVer
// опционален и по умолчанию не задан). Если конкретный сервер всё же пинит
// maxClientVer, значение подбирается без пересборки через
// BEAM_REALITY_CLIENT_VER (например BEAM_REALITY_CLIENT_VER=25.8.3).
//
// Автоматического перебора версий и вариантов ClientHello здесь больше нет: он
// ломался о два принципиальных момента. Во-первых, состояние перебора одно на
// (serverName, shortID) и живёт в памяти процесса, поэтому любой сетевой сбой
// (RST, обрыв, таймаут) выглядел для него как "вариант не подошёл" и сдвигал
// вариант сразу всем соединениям — включая те, которые только что работали.
// Во-вторых, половина вариантов оставляла в ClientHello гибридный keyshare
// X25519MLKEM768, с которым authKey у REALITY заведомо не сходится (см.
// комментарий про X25519MLKEM768 в ClientHandshake), а часть таких попыток
// вылетала с ошибкой ещё до рукопожатия — то есть до кода, который двигал
// перебор дальше, и клиент залипал на заведомо нерабочем варианте до
// перезапуска.
var defaultRealityClientVer = [3]byte{26, 7, 28}

func realityClientVer() [3]byte {
	if value, isSet := os.LookupEnv("BEAM_REALITY_CLIENT_VER"); isSet {
		if parsed, ok := parseRealityClientVer(value); ok {
			return parsed
		}
	}
	return defaultRealityClientVer
}

// parseRealityClientVer разбирает "26.7.28" в три байта, которые уезжают в
// session id.
func parseRealityClientVer(value string) ([3]byte, bool) {
	parts := strings.Split(strings.TrimSpace(value), ".")
	if len(parts) != 3 {
		return [3]byte{}, false
	}
	var version [3]byte
	for index, part := range parts {
		number, err := strconv.Atoi(strings.TrimSpace(part))
		if err != nil || number < 0 || number > 255 {
			return [3]byte{}, false
		}
		version[index] = byte(number)
	}
	return version, true
}

// realityDebugEnabled решает, печатать ли расширенную диагностику REALITY.
// debug.Enabled — старый путь через debug-сборку; BEAM_REALITY_DEBUG=1 —
// runtime-переключатель из "Параметров разработчика" (см.
// core/singbox/singbox.go), не требующий пересборки.
func realityDebugEnabled() bool {
	return debug.Enabled || os.Getenv("BEAM_REALITY_DEBUG") == "1"
}

func (e *RealityClientConfig) logf(ctx context.Context, format string, args ...any) {
	message := fmt.Sprintf(format, args...)
	if e.logger != nil {
		e.logger.InfoContext(ctx, message)
		return
	}
	fmt.Println(message)
}

const (
	// BEAM: жёсткий потолок на маскировочный запрос. У апстримового фолбэка не
	// было ни таймаута, ни контекста на запросе, ни лимита на тело ответа:
	// молчащий донор подвешивал горутину вместе с соединением и
	// HTTP/2-буферами навсегда, а говорливый качался целиком.
	realityFallbackTimeout = 5 * time.Second
	// Сколько байт тела донора читаем. Смысл чтения — только в том, чтобы трафик
	// выглядел как настоящий визит, а не в самой странице.
	realityFallbackReadCap = 64 << 10
	// Сколько маскировочных запросов допускаем одновременно на весь процесс.
	realityFallbackParallel = 4
)

var realityFallbackSlots = make(chan struct{}, realityFallbackParallel)

// acquireRealityFallbackSlot берёт слот, если он свободен, и никогда не ждёт:
// маскировка имеет смысл только сразу, ставить её в очередь незачем.
func acquireRealityFallbackSlot() bool {
	select {
	case realityFallbackSlots <- struct{}{}:
		return true
	default:
		return false
	}
}

func releaseRealityFallbackSlot() {
	select {
	case <-realityFallbackSlots:
	default:
	}
}

func realityClientFallback(ctx context.Context, uConn net.Conn, serverName string, fingerprint utls.ClientHelloID) {
	defer uConn.Close()
	ctx, cancel := context.WithTimeout(ctx, realityFallbackTimeout)
	defer cancel()
	transport := &http2.Transport{
		DialTLSContext: func(ctx context.Context, network, addr string, config *tls.Config) (net.Conn, error) {
			return uConn, nil
		},
		TLSClientConfig: &tls.Config{
			Time:    ntp.TimeFuncFromContext(ctx),
			RootCAs: adapter.RootPoolFromContext(ctx),
		},
	}
	// HTTP/2-транспорт держит на соединении свои read/write-горутины и буферы
	// фреймов. Без этого они жили ровно столько, сколько жил процесс.
	defer transport.CloseIdleConnections()
	client := &http.Client{
		Transport: transport,
		Timeout:   realityFallbackTimeout,
	}
	request, err := http.NewRequestWithContext(ctx, http.MethodGet, "https://"+serverName, nil)
	if err != nil {
		return
	}
	request.Header.Set("User-Agent", fingerprint.Client)
	request.AddCookie(&http.Cookie{Name: "padding", Value: strings.Repeat("0", mRand.Intn(32)+30)})
	response, err := client.Do(request)
	if err != nil {
		return
	}
	_, _ = io.CopyN(io.Discard, response.Body, realityFallbackReadCap)
	response.Body.Close()
}

func (e *RealityClientConfig) Clone() Config {
	return &RealityClientConfig{
		e.ctx,
		e.logger,
		e.uClient.Clone().(*UTLSClientConfig),
		e.publicKey,
		e.shortID,
	}
}

type realityVerifier struct {
	*utls.UConn
	serverName string
	authKey    []byte
	verified   bool
	// certBytes — суммарный размер сертификатов донора в байтах. Диагностика для
	// Xray issue #6356: если TLS-запись с сертификатом донора превышает 8192
	// байт, часть REALITY-серверов может отбраковывать валидных клиентов.
	certBytes int
}

func (c *realityVerifier) VerifyPeerCertificate(rawCerts [][]byte, verifiedChains [][]*x509.Certificate) error {
	for _, raw := range rawCerts {
		c.certBytes += len(raw)
	}
	p, _ := reflect.TypeFor[utls.Conn]().FieldByName("peerCertificates")
	certs := *(*([]*x509.Certificate))(unsafe.Add(unsafe.Pointer(c.Conn), p.Offset))
	if pub, ok := certs[0].PublicKey.(ed25519.PublicKey); ok {
		h := hmac.New(sha512.New, c.authKey)
		h.Write(pub)
		if bytes.Equal(h.Sum(nil), certs[0].Signature) {
			c.verified = true
			return nil
		}
	}
	opts := x509.VerifyOptions{
		DNSName:       c.serverName,
		Intermediates: x509.NewCertPool(),
	}
	for _, cert := range certs[1:] {
		opts.Intermediates.AddCert(cert)
	}
	if _, err := certs[0].Verify(opts); err != nil {
		return err
	}
	return nil
}

type realityClientConnWrapper struct {
	*utls.UConn
}

func (c *realityClientConnWrapper) ConnectionState() tls.ConnectionState {
	state := c.Conn.ConnectionState()
	//nolint:staticcheck
	return tls.ConnectionState{
		Version:                     state.Version,
		HandshakeComplete:           state.HandshakeComplete,
		DidResume:                   state.DidResume,
		CipherSuite:                 state.CipherSuite,
		NegotiatedProtocol:          state.NegotiatedProtocol,
		NegotiatedProtocolIsMutual:  state.NegotiatedProtocolIsMutual,
		ServerName:                  state.ServerName,
		PeerCertificates:            state.PeerCertificates,
		VerifiedChains:              state.VerifiedChains,
		SignedCertificateTimestamps: state.SignedCertificateTimestamps,
		OCSPResponse:                state.OCSPResponse,
		TLSUnique:                   state.TLSUnique,
	}
}

func (c *realityClientConnWrapper) Upstream() any {
	return c.UConn
}

// Due to low implementation quality, the reality server intercepted half close and caused memory leaks.
// We fixed it by calling Close() directly.
func (c *realityClientConnWrapper) CloseWrite() error {
	return c.Close()
}

func (c *realityClientConnWrapper) ReaderReplaceable() bool {
	return true
}

func (c *realityClientConnWrapper) WriterReplaceable() bool {
	return true
}
