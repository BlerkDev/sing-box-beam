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
	"sync"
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
	// BEAM: апстрим вырезает из ClientHello гибридную группу X25519MLKEM768.
	// Из-за этого наш хелло перестаёт совпадать с настоящим Chrome/Firefox
	// (короче примерно на 1.2 КБ и укладывается в один TCP-сегмент), а Xray
	// гибрид оставляет. REALITY-сервер (metacubex/utls/reality.go) умеет и то и
	// другое: сначала ищет keyshare X25519 длиной 32, и только если его нет —
	// берёт последние 32 байта из X25519MLKEM768, поэтому authKey не меняется.
	// Вернуть старое поведение: BEAM_REALITY_STRIP_MLKEM=1.
	// BEAM: вместо одного ручного флага перебираем варианты ClientHello
	// автоматически (см. realityVariants ниже). BEAM_REALITY_STRIP_MLKEM=1/0
	// остаётся жёстким оверрайдом и отключает перебор.
	variant, variantIndex, variantKey, variantPinned := e.realityVariant()
	stripMLKEM := variant.stripMLKEM
	if stripMLKEM {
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
	var beamKeyShareGroups []uint16
	for _, extension := range uConn.Extensions {
		if ks, ok := extension.(*utls.KeyShareExtension); ok {
			for _, share := range ks.KeyShares {
				beamKeyShareGroups = append(beamKeyShareGroups, uint16(share.Group))
			}
		}
	}
	if realityDebugEnabled() {
		e.logf(ctx, "REALITY BEAM: variant=%d stripMLKEM=%v keyShareGroups=%v helloLen=%d", variantIndex, stripMLKEM, beamKeyShareGroups, len(hello.Raw))
	}
	hello.SessionId = make([]byte, 32)
	copy(hello.Raw[39:], hello.SessionId)

	var nowTime time.Time
	if uConfig.Time != nil {
		nowTime = uConfig.Time()
	} else {
		nowTime = time.Now()
	}

	// BEAM: апстрим вшивает здесь версию клиента 1.8.1 и не менял её с тех пор,
	// как завезли REALITY. REALITY-сервер сверяет эти три байта с
	// minClientVer/maxClientVer (см. metacubex/utls/reality.go, условие перед
	// hs.c.conn = conn), и если провайдер поднял minClientVer — любой sing-box
	// отваливается с "reality verification failed" на КАЖДОМ соединении, тогда как
	// Xray с тем же сервером работает: он отдаёт свою реальную версию (25.x).
	// Представляемся актуальным Xray, чтобы проходить такую фильтрацию.
	hello.SessionId[0] = variant.clientVer[0]
	hello.SessionId[1] = variant.clientVer[1]
	hello.SessionId[2] = variant.clientVer[2]
	hello.SessionId[3] = 0
	// BEAM: метку времени берём из uConfig.Time (NTP-коррекция sing-box), а не из
	// time.Now(): REALITY-сервер сверяет её с maxTimeDiff, и при сбитых локальных
	// часах получаем ровно то же "reality verification failed".
	binary.BigEndian.PutUint32(hello.SessionId[4:], uint32(nowTime.Unix()))
	copy(hello.SessionId[8:], e.shortID[:])
	if realityDebugEnabled() {
		e.logf(ctx, "REALITY BEAM: hello.sessionId[:16]=%v", hello.SessionId[:16])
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
		e.logf(ctx, "REALITY BEAM: hello.sessionId=%v authKey=%v", hello.SessionId, authKey)
	}

	// BEAM: пока рабочий вариант ClientHello ещё не найден, ограничиваем ожидание
	// рукопожатия. Сервер, которому не понравился наш хелло, умеет просто молчать
	// (ушёл в fallback на недоступный dest), и без этого перебор вставал бы на
	// десятки секунд на каждой попытке.
	handshakeCtx := ctx
	if !variantPinned && variantIndex >= 0 {
		var cancel context.CancelFunc
		handshakeCtx, cancel = context.WithTimeout(ctx, realityVariantProbeTimeout)
		defer cancel()
	}
	err = uConn.HandshakeContext(handshakeCtx)
	if err != nil {
		// BEAM: сюда попадают в том числе таймауты чтения ответа на ClientHello —
		// именно так выглядит сервер, дропнувший наш хелло целиком. Раньше перебор
		// здесь не двигался и мог залипнуть на неподходящем варианте навсегда.
		// BEAM: сам перебор двигаем всегда, а лог — только под отладкой: на
		// молчащем сервере сюда попадает каждое соединение браузера.
		if nextIndex := realityVariantFailed(variantKey, variantIndex); nextIndex != variantIndex && realityDebugEnabled() {
			next := realityVariants[nextIndex]
			e.logf(ctx, "REALITY BEAM: рукопожатие не состоялось (%s), вариант %d -> %d (stripMLKEM=%v ver=%d.%d.%d)",
				err, variantIndex, nextIndex, next.stripMLKEM, next.clientVer[0], next.clientVer[1], next.clientVer[2])
		}
		return nil, err
	}

	if realityDebugEnabled() {
		e.logf(ctx, "REALITY BEAM: verified=%v variant=%d (stripMLKEM=%v ver=%d.%d.%d)", verifier.verified, variantIndex, variant.stripMLKEM, variant.clientVer[0], variant.clientVer[1], variant.clientVer[2])
	}

	if !verifier.verified {
		// BEAM: апстрим отдаёт одно слово "reality verification failed" сразу на четыре
		// разные причины. Сертификат, который мы получили, различает главное:
		// ed25519-ключ без цепочки — сервер нас узнал, но не сошёлся authKey;
		// настоящий CA-серт подставного сайта — сервер не счёл нас REALITY-клиентом
		// и ушёл в fallback на dest.
		//
		// BEAM: вся диагностика ниже теперь под realityDebugEnabled(). Раньше она
		// печаталась всегда, а с перебором вариантов неудачная верификация стала
		// штатным событием: на каждое соединение уходило по три-четыре Sprintf с
		// разбором сертификатов, и это при десятках соединений от браузера разом.
		if realityDebugEnabled() {
			if certs := uConn.ConnectionState().PeerCertificates; len(certs) > 0 {
				e.logf(ctx, "REALITY BEAM: certs=%d certBytes=%d leafSubject=%q leafIssuer=%q dns=%v notAfter=%s pubKey=%T",
					len(certs), verifier.certBytes, certs[0].Subject.String(), certs[0].Issuer.String(),
					certs[0].DNSNames, certs[0].NotAfter.Format(time.RFC3339), certs[0].PublicKey)
				// Диагностика гипотезы из Xray issue #6356: TLS-запись с сертификатом
				// донора больше 8192 байт может сама по себе рвать хендшейк на части
				// edge-нод, независимо от версии клиента/keyshare.
				if verifier.certBytes > 8192 {
					e.logf(ctx, "REALITY BEAM: сертификаты донора весят %d байт (> 8192) — похоже на Xray issue #6356", verifier.certBytes)
				}
			} else {
				e.logf(ctx, "REALITY BEAM: сервер не прислал ни одного сертификата")
			}
			e.logf(ctx, "REALITY BEAM: serverName=%s shortID=%x clientTime=%s variant=%d (stripMLKEM=%v ver=%d.%d.%d)",
				e.uClient.ServerName(), e.shortID[:], nowTime.Format(time.RFC3339),
				variantIndex, variant.stripMLKEM, variant.clientVer[0], variant.clientVer[1], variant.clientVer[2])
		}
		if nextIndex := realityVariantFailed(variantKey, variantIndex); nextIndex != variantIndex && realityDebugEnabled() {
			next := realityVariants[nextIndex]
			e.logf(ctx, "REALITY BEAM: следующая попытка пойдёт вариантом %d (stripMLKEM=%v ver=%d.%d.%d)",
				nextIndex, next.stripMLKEM, next.clientVer[0], next.clientVer[1], next.clientVer[2])
		}
		// BEAM: фолбэк на донора имитирует поведение обычного браузера, но стоит
		// дорого — это отдельный HTTP/2-запрос по уже поднятому соединению. Пока
		// рабочий вариант ClientHello не найден, верификация падает пачками, и
		// запуск фолбэка на каждую неудачу давал постоянный паразитный трафик и
		// гору висящих горутин. Маскировка нужна там, где сервер нас узнал и
		// отказал, то есть на закреплённом варианте, и не чаще, чем разрешает
		// realityFallbackParallel.
		if variantPinned && acquireRealityFallbackSlot() {
			go func() {
				defer releaseRealityFallbackSlot()
				realityClientFallback(e.ctx, uConn, e.uClient.ServerName(), e.uClient.id)
			}()
		} else {
			// Соединение закрывал сам фолбэк. Если мы его не запускаем, закрыть
			// нужно здесь, иначе утечёт уже настоящий сокет.
			uConn.Close()
		}
		return nil, E.New("reality verification failed")
	}

	realityVariantSucceeded(variantKey, variantIndex)
	return &realityClientConnWrapper{uConn}, nil
}

// BEAM: разные REALITY-серверы принимают разный ClientHello. Xray 25.x+ понимает
// гибридный keyshare X25519MLKEM768 (берёт из него последние 32 байта), а более
// старые серверы ищут только чистый X25519 длиной 32 и, не найдя его, вообще не
// считают нас REALITY-клиентом: уходят в fallback на dest, а клиент видит
// "reality verification failed" при нулевом трафике. Точно так же сервер может
// отфильтровать нас по minClientVer/maxClientVer. Угадать нужную комбинацию
// заранее нельзя, поэтому перебираем её по неудачным попыткам и запоминаем
// сработавшую для конкретной пары (serverName, shortID).
type realityVariant struct {
	stripMLKEM bool
	clientVer  [3]byte
}

// Порядок важен. Сначала идут варианты без гибридного keyshare: такой хелло
// укладывается в один TCP-сегмент, а REALITY-сервер ищет чистый X25519 в первую
// очередь, поэтому его принимают все версии сервера. Гибрид нужен только для
// более достоверного отпечатка Chrome/Firefox, поэтому пробуем его после того,
// как связь в принципе получилась.
// Про версии: Xray начиная с v26.7.11 сам подставляет minClientVer = 26.3.27,
// если админ его не задал. Любой клиент, объявивший версию ниже, отбрасывается
// в fallback — а апстримовый sing-box вшивает 1.8.1 и никогда её не менял. Обратный
// случай тоже встречается: панели типа 3x-ui выставляют maxClientVer (например
// 25.9.11), и тогда слишком новая версия тоже не проходит. Единого значения, которое
// устроит все серверы, не существует, поэтому перебираем три точки диапазона.
//
// Порядок важен. Сначала идут варианты без гибридного keyshare: такой хелло
// укладывается в один TCP-сегмент, а REALITY-сервер ищет чистый X25519 в первую
// очередь, поэтому его принимают все версии сервера.
var realityVariants = []realityVariant{
	{stripMLKEM: true, clientVer: [3]byte{26, 7, 28}},
	{stripMLKEM: true, clientVer: [3]byte{25, 8, 3}},
	{stripMLKEM: true, clientVer: [3]byte{1, 8, 1}},
	{stripMLKEM: false, clientVer: [3]byte{26, 7, 28}},
	{stripMLKEM: false, clientVer: [3]byte{25, 8, 3}},
	{stripMLKEM: false, clientVer: [3]byte{1, 8, 1}},
}

// parseRealityClientVer разбирает "26.7.28" в три байта, которые уезжают в session
// id. Нужен, чтобы подобрать версию под minClientVer/maxClientVer конкретного
// сервера без пересборки.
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

const (
	// Сколько ждём ответ сервера, пока рабочий вариант ещё не найден. Было 10
	// секунд: браузер открывает соединения десятками, и на неподходящем варианте
	// все они одновременно висели в пробинге, держа сокеты и буферы TUN-стека.
	realityVariantProbeTimeout = 4 * time.Second
	// Сколько неудач подряд нужно, чтобы усомниться в уже сработавшем варианте.
	// Было 8 — столько набегает за секунды обычного сёрфинга, и закрепление
	// срывалось на полностью рабочем сервере, запуская новый круг переборов.
	realityVariantRepinAfter = 32
	// Свежий успех защищает закреплённый вариант: если этим ClientHello только
	// что было живое соединение, пачка сбоев — не повод менять его всем
	// остальным соединениям.
	realityVariantRepinCooldown = 30 * time.Second
)

// realityVariantState помнит выбранный для сервера вариант, срабатывал ли он
// хоть раз и сколько неудач подряд накопилось после этого.
type realityVariantState struct {
	index    int
	pinned   bool
	failures int
	// BEAM: когда этим вариантом последний раз было успешное соединение. Нужно,
	// чтобы пачка одновременных сбоев не срывала закрепление у варианта, который
	// только что работал.
	lastSuccess time.Time
}

var (
	realityVariantAccess sync.Mutex
	realityVariantStates = make(map[string]*realityVariantState)
)

// вызывать под realityVariantAccess
func realityVariantStateLocked(key string) *realityVariantState {
	state := realityVariantStates[key]
	if state == nil {
		state = &realityVariantState{}
		realityVariantStates[key] = state
	}
	if state.index < 0 || state.index >= len(realityVariants) {
		state.index = 0
	}
	return state
}

// realityDebugEnabled решает, печатать ли расширенную диагностику REALITY
// (какой вариант ClientHello использован, что ответил сервер, сертификаты).
// debug.Enabled — старый путь через debug-сборку; BEAM_REALITY_DEBUG=1 —
// новый runtime-переключатель из "Параметров разработчика" (см.
// core/singbox/singbox.go), не требующий пересборки или ручного "set" в
// терминале перед каждым запуском.
func realityDebugEnabled() bool {
	return debug.Enabled || os.Getenv("BEAM_REALITY_DEBUG") == "1"
}

// realityVariant возвращает вариант для этой попытки, его номер, ключ сервера и
// признак того, что вариант уже проверен успешным соединением.
func (e *RealityClientConfig) realityVariant() (realityVariant, int, string, bool) {
	key := e.uClient.ServerName() + "|" + hex.EncodeToString(e.shortID[:])
	forcedStrip, stripIsSet := os.LookupEnv("BEAM_REALITY_STRIP_MLKEM")
	forcedVer, verIsSet := os.LookupEnv("BEAM_REALITY_CLIENT_VER")
	if stripIsSet || verIsSet {
		// Ручной оверрайд отключает перебор целиком: берём первый вариант за
		// основу и заменяем то, что задали явно.
		forced := realityVariants[0]
		if stripIsSet {
			forced.stripMLKEM = forcedStrip == "1"
		}
		if parsed, ok := parseRealityClientVer(forcedVer); ok {
			forced.clientVer = parsed
		}
		return forced, -1, key, true
	}
	realityVariantAccess.Lock()
	defer realityVariantAccess.Unlock()
	state := realityVariantStateLocked(key)
	return realityVariants[state.index], state.index, key, state.pinned
}

// realityVariantSucceeded закрепляет вариант: дальше одиночные сбои его уже не
// сдвигают.
func realityVariantSucceeded(key string, index int) {
	if index < 0 {
		return
	}
	realityVariantAccess.Lock()
	defer realityVariantAccess.Unlock()
	state := realityVariantStateLocked(key)
	state.index = index
	state.pinned = true
	state.failures = 0
	state.lastSuccess = time.Now()
}

// realityVariantFailed решает, менять ли вариант после неудачи, и возвращает
// номер варианта для следующей попытки.
//
// Если вариант уже когда-то срабатывал, мы его не трогаем: одиночные сбои бывают
// и на полностью рабочем сервере (браузер открывает десятки соединений сразу), а
// перебор в этот момент ломал бы те соединения, которые до этого работали.
// Сдвигаемся только пока рабочий вариант не найден или если закреплённый вариант
// набрал realityVariantRepinAfter неудач подряд без единого успеха.
func realityVariantFailed(key string, index int) int {
	if index < 0 {
		return index
	}
	realityVariantAccess.Lock()
	defer realityVariantAccess.Unlock()
	state := realityVariantStateLocked(key)
	if state.index != index {
		// Параллельное соединение уже выбрало другой вариант — уважаем его выбор.
		return state.index
	}
	state.failures++
	if state.pinned {
		// BEAM: закреплённый вариант отпускаем только если он давно не давал
		// успеха. Одного счётчика неудач не хватало: на живом сервере лимит
		// набирался за секунды, вариант срывался с закрепления, начинался новый
		// перебор с probe-таймаутами — и так по кругу, на ровном месте.
		if state.failures < realityVariantRepinAfter || time.Since(state.lastSuccess) < realityVariantRepinCooldown {
			return state.index
		}
	}
	state.index = (index + 1) % len(realityVariants)
	state.pinned = false
	state.failures = 0
	return state.index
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
	// было ни таймаута на клиенте, ни контекста на запросе, ни лимита на тело
	// ответа: молчащий донор подвешивал горутину вместе с соединением и
	// HTTP/2-буферами навсегда, а говорливый качался целиком.
	realityFallbackTimeout = 5 * time.Second
	// Сколько байт тела донора читаем. Смысл чтения — только в том, чтобы трафик
	// выглядел как настоящий визит, а не в самой странице.
	realityFallbackReadCap = 64 << 10
	// Сколько маскировочных запросов допускаем одновременно на весь процесс.
	realityFallbackParallel = 2
)

var realityFallbackSlots = make(chan struct{}, realityFallbackParallel)

// acquireRealityFallbackSlot берёт слот, если он свободен, и никогда не ждёт:
// маскировка имеет смысл только сразу, ставить её в очередь незачем — именно
// накопление таких отложенных запросов и съедало процессор с памятью.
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
	// certBytes — суммарный размер сертификатов донора в байтах. Диагностика
	// для Xray issue #6356: если TLS-запись с сертификатом донора превышает
	// 8192 байт, часть REALITY-серверов может отбраковывать валидных клиентов.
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
