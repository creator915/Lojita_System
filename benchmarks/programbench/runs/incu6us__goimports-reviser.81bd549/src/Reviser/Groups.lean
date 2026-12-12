import Reviser.Types
namespace Reviser.Groups
open Reviser.Types

private def stdPaths : List String := (
  "archive/tar archive/zip bufio bytes cmp compress/bzip2 compress/flate compress/gzip " ++
  "compress/lzw compress/zlib container/heap container/list container/ring context " ++
  "crypto crypto/aes crypto/cipher crypto/des crypto/dsa crypto/ecdh crypto/ecdsa " ++
  "crypto/ed25519 crypto/elliptic crypto/fips140 crypto/hkdf crypto/hmac crypto/hpke " ++
  "crypto/internal/boring crypto/internal/fips140 crypto/internal/randutil crypto/md5 " ++
  "crypto/mlkem crypto/pbkdf2 crypto/rand crypto/rc4 crypto/rsa crypto/sha1 " ++
  "crypto/sha256 crypto/sha3 crypto/sha512 crypto/subtle crypto/tls crypto/x509 " ++
  "crypto/x509/pkix database/sql database/sql/driver debug/buildinfo debug/dwarf " ++
  "debug/elf debug/gosym debug/macho debug/pe debug/plan9obj embed encoding " ++
  "encoding/ascii85 encoding/asn1 encoding/base32 encoding/base64 encoding/binary " ++
  "encoding/csv encoding/gob encoding/hex encoding/json encoding/pem encoding/xml errors " ++
  "expvar flag fmt go/ast go/build go/build/constraint go/constant go/doc go/doc/comment " ++
  "go/format go/importer go/parser go/printer go/scanner go/token go/types go/version " ++
  "hash hash/adler32 hash/crc32 hash/crc64 hash/fnv hash/maphash html html/template " ++
  "image image/color image/color/palette image/draw image/gif image/internal/imageutil " ++
  "image/jpeg image/png index/suffixarray internal/abi internal/bisect internal/buildcfg " ++
  "internal/bytealg internal/byteorder internal/cfg internal/chacha8rand " ++
  "internal/coverage internal/coverage/cfile internal/cpu internal/filepathlite " ++
  "internal/fmtsort internal/fuzz internal/goarch internal/godebug internal/godebugs " ++
  "internal/goexperiment internal/goos internal/goroot internal/goversion internal/msan " ++
  "internal/nettrace internal/oserror internal/pkgbits internal/platform internal/poll " ++
  "internal/profile internal/race internal/reflectlite internal/runtime/atomic " ++
  "internal/saferio internal/singleflight internal/stringslite internal/synctest " ++
  "internal/syscall/unix internal/sysinfo internal/testenv internal/testlog " ++
  "internal/trace internal/trace/tracev2 internal/types/errors internal/unsafeheader " ++
  "internal/zstd io io/fs io/ioutil iter log log/internal log/slog log/syslog maps math " ++
  "math/big math/bits math/cmplx math/rand math/rand/v2 mime mime/multipart " ++
  "mime/quotedprintable net net/http net/http/cgi net/http/cookiejar net/http/fcgi " ++
  "net/http/httptest net/http/httptrace net/http/httputil net/http/internal " ++
  "net/http/internal/ascii net/http/pprof net/mail net/netip net/rpc net/rpc/jsonrpc " ++
  "net/smtp net/textproto net/url os os/exec os/exec/internal/fdtest os/signal os/user " ++
  "path path/filepath plugin reflect regexp regexp/syntax runtime runtime/cgo " ++
  "runtime/coverage runtime/debug runtime/metrics runtime/pprof runtime/race " ++
  "runtime/trace slices sort strconv strings structs sync sync/atomic syscall syscall/js " ++
  "testing testing/fstest testing/internal/testdeps testing/iotest testing/quick " ++
  "testing/slogtest testing/synctest text/scanner text/tabwriter text/template " ++
  "text/template/parse time time/tzdata unicode unicode/utf16 unicode/utf8 unique unsafe " ++
  "vendor/golang.org/x/crypto/chacha20 vendor/golang.org/x/crypto/chacha20poly1305 " ++
  "vendor/golang.org/x/crypto/cryptobyte vendor/golang.org/x/net/dns/dnsmessage " ++
  "vendor/golang.org/x/net/http/httpguts vendor/golang.org/x/net/http/httpproxy " ++
  "vendor/golang.org/x/net/http2/hpack vendor/golang.org/x/net/idna " ++
  "vendor/golang.org/x/net/nettest vendor/golang.org/x/sys/cpu " ++
  "vendor/golang.org/x/text/transform vendor/golang.org/x/text/unicode/norm weak").splitOn " "

def isStd (path : String) : Bool := stdPaths.contains path

private def classify (cfg : Config) (companies : List String) (i : ImportSpec) : String :=
  if i.name == "_" && cfg.order.contains "blanked" then "blanked"
  else if i.name == "." && cfg.order.contains "dotted" then "dotted"
  else if isStd i.path then "std"
  else if !cfg.project.isEmpty &&
          (i.path == cfg.project || i.path.startsWith (cfg.project ++ "/")) then "project"
  else if cfg.order.contains "company" && companies.any (fun p => i.path.startsWith p)
       then "company"
  else "general"

private def byPath (a b : ImportSpec) : Bool :=
  if a.path == b.path then decide (a.name ≤ b.name) else decide (a.path ≤ b.path)

private def blocks (separate : Bool) (xs : List ImportSpec) : List (List ImportSpec) :=
  if separate then
    let (plain, named) := xs.partition (fun i => i.name.isEmpty)
    [plain.mergeSort byPath, named.mergeSort byPath].filter (fun ys => !ys.isEmpty)
  else if xs.isEmpty then []
  else [xs.mergeSort byPath]

def groups (cfg : Config) (imps : List ImportSpec) : List (List ImportSpec) :=
  let companies := if cfg.company.isEmpty then [] else
    (cfg.company.splitOn ",").map (fun s => s.trimAscii.toString)
  let tagged := imps.map fun i => (classify cfg companies i, i)
  cfg.order.flatMap fun tag =>
    blocks cfg.separate (tagged.filterMap fun (k, i) => if k == tag then some i else none)

end Reviser.Groups
