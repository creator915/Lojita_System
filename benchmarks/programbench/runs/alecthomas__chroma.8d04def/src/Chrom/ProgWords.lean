import Chrom.ProgScan
namespace Chrom.ProgWords

def goGroups : List (String × List String) := [
  ("Keyword", "break case continue default defer else fallthrough for go goto if range return select switch".splitOn " "),
  ("KeywordDeclaration", "chan const func interface map struct type var".splitOn " "),
  ("KeywordNamespace", "import package".splitOn " "),
  ("KeywordConstant", "true false iota nil".splitOn " "),
  ("KeywordType", "any byte rune bool string complex64 complex128 float float32 float64 int int8 int16 int32 int64 uint uint8 uint16 uint32 uint64 uintptr error".splitOn " ")
]

def goCallGroups : List (String × List String) := [
  ("Keyword", "break case continue default defer else fallthrough for go goto if range return select switch".splitOn " "),
  ("KeywordDeclaration", "chan const func interface map struct type var".splitOn " "),
  ("KeywordNamespace", "import package".splitOn " "),
  ("KeywordConstant", "true false iota nil".splitOn " "),
  ("KeywordType", "any".splitOn " "),
  ("NameFunction", "comparable".splitOn " "),
  ("NameBuiltin", "byte rune bool string complex complex64 complex128 float float32 float64 int int8 int16 int32 int64 uint uint8 uint16 uint32 uint64 uintptr error append cap clear close copy delete imag len make max min new panic print println real recover".splitOn " ")
]

def pythonGroups : List (String × List String) := [
  ("OperatorWord", "and in is not or".splitOn " "),
  ("Keyword", "as assert async await break case class continue def del elif else except finally for global if lambda match nonlocal pass raise return try while with yield".splitOn " "),
  ("KeywordNamespace", "from import".splitOn " "),
  ("NameBuiltin", "print __import__ abs all any bin bool bytearray bytes chr classmethod compile complex delattr dict dir divmod enumerate eval filter float format frozenset getattr globals hasattr hash hex id input int isinstance issubclass iter len list locals map max memoryview min next object oct open ord pow property range repr reversed round set setattr slice sorted staticmethod str sum super tuple type vars zip".splitOn " "),
  ("KeywordConstant", "True False None".splitOn " "),
  ("NameBuiltinPseudo", "NotImplemented Ellipsis self cls".splitOn " "),
  ("NameVariableMagic", "__annotations__ __bases__ __class__ __closure__ __code__ __defaults__ __dict__ __doc__ __file__ __func__ __globals__ __kwdefaults__ __module__ __mro__ __name__ __objclass__ __qualname__ __self__ __slots__".splitOn " "),
  ("NameFunctionMagic", "__new__ __init__ __repr__ __str__ __bytes__ __format__ __lt__ __le__ __eq__ __ne__ __gt__ __ge__ __hash__ __bool__ __call__ __len__ __length_hint__ __getitem__ __setitem__ __delitem__ __missing__ __iter__ __reversed__ __contains__ __add__ __sub__ __mul__ __matmul__ __truediv__ __floordiv__ __mod__ __divmod__ __pow__ __lshift__ __rshift__ __and__ __xor__ __or__ __radd__ __rsub__ __rmul__ __iadd__ __isub__ __imul__ __neg__ __pos__ __abs__ __invert__ __complex__ __int__ __float__ __index__ __round__ __enter__ __exit__ __await__ __aiter__ __anext__ __aenter__ __aexit__ __next__ __del__ __getattr__ __setattr__ __delattr__ __getattribute__ __get__ __set__ __delete__ __instancecheck__ __subclasscheck__ __dir__".splitOn " "),
  ("NameException", "NotImplementedError BaseException Exception ArithmeticError AssertionError AttributeError BufferError BytesWarning ChildProcessError ConnectionError BrokenPipeError ConnectionAbortedError ConnectionRefusedError ConnectionResetError DeprecationWarning EOFError EnvironmentError FileExistsError FileNotFoundError FloatingPointError FutureWarning GeneratorExit IOError ImportError ImportWarning IndentationError IndexError InterruptedError IsADirectoryError KeyError KeyboardInterrupt LookupError MemoryError ModuleNotFoundError NameError NotADirectoryError OSError OverflowError PendingDeprecationWarning PermissionError ProcessLookupError RecursionError ReferenceError ResourceWarning RuntimeError RuntimeWarning StopAsyncIteration StopIteration SyntaxError SyntaxWarning SystemError SystemExit TabError TimeoutError TypeError UnboundLocalError UnicodeDecodeError UnicodeEncodeError UnicodeError UnicodeTranslateError UnicodeWarning UserWarning ValueError Warning WindowsError ZeroDivisionError".splitOn " ")
]

def python2Groups : List (String × List String) := [
  ("OperatorWord", "and in is not or".splitOn " "),
  ("Keyword", "as assert break class continue def del elif else except exec finally for global if lambda pass print raise return try while with yield".splitOn " "),
  ("KeywordNamespace", "from import".splitOn " "),
  ("NameBuiltinPseudo", "True False None NotImplemented Ellipsis self cls".splitOn " "),
  ("NameBuiltin", "__import__ abs all any apply basestring bin bool buffer bytearray bytes callable chr classmethod cmp coerce compile complex delattr dict dir divmod enumerate eval execfile exit file filter float frozenset getattr globals hasattr hash hex id input int intern isinstance issubclass iter len list locals long map max min next object oct open ord pow property range raw_input reduce reload repr reversed round set setattr slice sorted staticmethod str sum super tuple type unichr unicode vars xrange zip".splitOn " "),
  ("NameVariableMagic", "__bases__ __class__ __closure__ __code__ __defaults__ __dict__ __doc__ __file__ __func__ __globals__ __module__ __mro__ __name__ __self__ __slots__ __metaclass__".splitOn " "),
  ("NameFunctionMagic", "__new__ __init__ __repr__ __str__ __lt__ __le__ __eq__ __ne__ __gt__ __ge__ __hash__ __call__ __len__ __getitem__ __setitem__ __delitem__ __missing__ __iter__ __reversed__ __contains__ __add__ __sub__ __mul__ __truediv__ __floordiv__ __mod__ __divmod__ __pow__ __lshift__ __rshift__ __and__ __xor__ __or__ __radd__ __rsub__ __rmul__ __iadd__ __isub__ __imul__ __neg__ __pos__ __abs__ __invert__ __complex__ __int__ __float__ __index__ __enter__ __exit__ __del__ __getattr__ __setattr__ __delattr__ __getattribute__ __get__ __set__ __delete__ __instancecheck__ __subclasscheck__".splitOn " "),
  ("NameException", "NotImplementedError BaseException Exception ArithmeticError AssertionError AttributeError DeprecationWarning EOFError EnvironmentError FloatingPointError FutureWarning GeneratorExit IOError ImportError ImportWarning IndentationError IndexError KeyError KeyboardInterrupt LookupError MemoryError NameError OSError OverflowError PendingDeprecationWarning ReferenceError RuntimeError RuntimeWarning StandardError StopIteration SyntaxError SyntaxWarning SystemError SystemExit TabError TypeError UnboundLocalError UnicodeDecodeError UnicodeEncodeError UnicodeError UnicodeTranslateError UnicodeWarning UserWarning ValueError Warning WindowsError ZeroDivisionError".splitOn " ")
]

def jsGroups : List (String × List String) := [
  ("KeywordReserved", "abstract async await boolean byte char class const debugger double enum export extends final float goto implements import int interface long native package private protected public short static super synchronized throws transient using volatile".splitOn " "),
  ("Keyword", "break case catch continue default delete do else finally for if in instanceof new of return switch this throw try typeof void while yield".splitOn " "),
  ("NameBuiltin", "eval Array Boolean Date Error Function Math Number Object Promise Proxy RegExp String decodeURI decodeURIComponent document encodeURI encodeURIComponent isFinite isNaN parseFloat parseInt window".splitOn " "),
  ("KeywordConstant", "false null true undefined NaN Infinity".splitOn " "),
  ("KeywordDeclaration", "function var let with".splitOn " ")
]

def tsGroups : List (String × List String) := [
  ("KeywordReserved", "abstract as async boolean class const debugger declare enum export extends from get goto implements import interface namespace package private protected public readonly require set static super type using constructor global".splitOn " "),
  ("Keyword", "await break case catch continue default delete do else finally for if in instanceof is keyof infer new of return switch this throw try typeof void while yield".splitOn " "),
  ("NameBuiltin", "eval Array Boolean Date Error Function Math Number Object RegExp String decodeURI decodeURIComponent document encodeURI encodeURIComponent isFinite isNaN parseFloat parseInt window".splitOn " "),
  ("KeywordConstant", "false null true undefined NaN Infinity".splitOn " "),
  ("KeywordDeclaration", "function var let with".splitOn " "),
  ("KeywordType", "number object string symbol unique unknown any bigint never".splitOn " ")
]

def cGroups : List (String × List String) := [
  ("Keyword", "asm auto break case const continue default do else enum extern for goto if register return sizeof static struct switch typedef union volatile while".splitOn " "),
  ("KeywordType", "bool char char8_t char16_t char32_t double float int long short signed unsigned void wchar_t size_t ssize_t ptrdiff_t wint_t time_t clock_t mode_t off_t pid_t uint8_t uint16_t uint32_t uint64_t int8_t int16_t int32_t int64_t intptr_t uintptr_t intmax_t uintmax_t int_least8_t int_fast32_t int128_t uint128_t float_t double_t offset_t blksize_t blkcnt_t clockid_t cpu_set_t dev_t fsblkcnt_t fsfilcnt_t fpos_t gid_t id_t ino_t ino64_t key_t nlink_t off64_t pthread_attr_t pthread_barrier_t pthread_barrierattr_t pthread_cond_t pthread_condattr_t pthread_key_t pthread_mutex_t pthread_mutexattr_t pthread_once_t pthread_rwlock_t pthread_rwlockattr_t pthread_spinlock_t pthread_t register_t rlim_t sa_family_t sig_atomic_t sigset_t socklen_t speed_t suseconds_t tcflag_t termios_t timer_t uid_t useconds_t fenv_t fexcept_t max_align_t uint_least8_t".splitOn " "),
  ("NameBuiltin", "false true NULL".splitOn " "),
  ("KeywordReserved", "inline restrict typename __asm __cdecl __declspec __inline __forceinline".splitOn " ")
]

def cppGroups : List (String × List String) := [
  ("Keyword", "alignas alignof asm auto break case catch class co_await co_return co_yield concept const consteval constexpr const_cast continue decltype default delete do dynamic_cast else enum explicit export extern final for friend goto if mutable namespace new noexcept nullptr operator override private protected public register reinterpret_cast requires restrict return sizeof static static_assert static_cast struct switch template this thread_local throw try typedef typeid typename union using virtual volatile while".splitOn " "),
  ("KeywordType", "bool char char8_t char16_t char32_t double float int long short signed unsigned void wchar_t uint8_t uint16_t uint32_t uint64_t int8_t int16_t int32_t int64_t int_least8_t int_fast32_t uint_least8_t".splitOn " "),
  ("NameBuiltin", "false true NULL".splitOn " "),
  ("KeywordReserved", "inline __asm __cdecl __declspec __inline __forceinline".splitOn " ")
]

def javaGroups : List (String × List String) := [
  ("KeywordDeclaration", "abstract class const enum extends final implements interface native private protected public record sealed static strictfp super synchronized throws transient var volatile yield".splitOn " "),
  ("Keyword", "assert break case catch continue default do else finally for goto if instanceof new return switch this throw try while".splitOn " "),
  ("KeywordType", "boolean byte char double float int long short void".splitOn " "),
  ("KeywordNamespace", "import package".splitOn " "),
  ("KeywordConstant", "true false null".splitOn " ")
]

def rustGroups : List (String × List String) := [
  ("KeywordReserved", "abstract become do final macro override priv try typeof unsized virtual yield".splitOn " "),
  ("Keyword", "as async await box break const continue crate dyn else enum extern fn for if impl in loop match mod move mut pub ref return static struct super trait type union unsafe use where while".splitOn " "),
  ("KeywordConstant", "false true".splitOn " "),
  ("KeywordDeclaration", "let".splitOn " "),
  ("NameBuiltinPseudo", "Self self".splitOn " "),
  ("KeywordType", "i8 i16 i32 i64 i128 isize u8 u16 u32 u64 u128 usize f32 f64 bool char str".splitOn " "),
  ("NameBuiltin", "String Vec Box Option Some None Result Ok Err Default Clone Copy Send Sync Sized Unpin ToString ToOwned AsRef AsMut Eq Ord PartialEq PartialOrd From Into Iterator IntoIterator Extend Fn FnMut FnOnce Drop".splitOn " ")
]

def wordscsharp : List (String × List String) := [
  ("KeywordDeclaration", "abstract async const enum explicit extern implicit internal operator override private protected public sealed static unsafe volatile partial".splitOn " "),
  ("Keyword", "add alias as await base break by case catch checked class continue default delegate do else equals event finally for foreach from get goto if in init interface into is let lock namespace new on orderby out params readonly record ref return select set sizeof stackalloc struct switch this throw try typeof unchecked using virtual void where while yield ascending descending fixed group join remove value".splitOn " "),
  ("KeywordType", "bool byte char decimal double dynamic float int long object sbyte short uint ulong var string ushort".splitOn " "),
  ("KeywordConstant", "false null true".splitOn " ")
]

def wordskotlin : List (String × List String) := [
  ("Keyword", "abstract annotation as break by catch class const constructor continue data delegate do dynamic else enum external false final finally for fun get if import in infix init inline interface internal is it null object open operator out override package private protected public return sealed set super suspend this throw true try typealias typeof val var when where while actual companion crossinline expect field file inner lateinit noinline param property receiver reified setparam tailrec value vararg".splitOn " ")
]

def wordsscala : List (String × List String) := [
  ("Keyword", "abstract case catch class def do else extends final finally for if implicit import lazy match new object override package private protected requires return sealed super this throw trait try type val var while with yield forSome".splitOn " "),
  ("KeywordConstant", "false null true".splitOn " ")
]

def wordsswift : List (String × List String) := [
  ("Keyword", "as break case catch continue default defer do else for guard if in is repeat return switch throw try where while fallthrough".splitOn " "),
  ("NameBuiltinPseudo", "assert sizeof print println debugPrint abs min max map filter stride".splitOn " "),
  ("KeywordDeclaration", "class deinit enum extension func import init internal let operator private protocol public static struct typealias var subscript".splitOn " "),
  ("KeywordReserved", "dynamic final get infix lazy override set throws unowned convenience didSet indirect inout mutating nonmutating optional postfix precedence prefix required rethrows weak willSet".splitOn " "),
  ("KeywordConstant", "false nil self Self super true dynamicType _".splitOn " "),
  ("NameBuiltin", "String Int Float Double Bool Character Array UInt Void Any AnyObject Int8 Int16 Int32 Int64 UInt8 UInt16 UInt32 UInt64 Dictionary Optional Equatable Hashable".splitOn " ")
]

def wordsruby : List (String × List String) := [
  ("Keyword", "alias begin break case class def do else elsif end ensure for if in module next raise redo rescue return retry super then until when while yield BEGIN END undef unless".splitOn " "),
  ("OperatorWord", "and not or".splitOn " "),
  ("KeywordPseudo", "catch false new nil private protected public throw true loop include extend attr attr_accessor attr_reader attr_writer module_function initialize".splitOn " "),
  ("NameBuiltin", "clone exec hash open proc require select self sub String Float Array print printf sprintf caller binding lambda p puts gets load freeze Integer name class_eval send instance_eval to_s inspect exit sleep warn".splitOn " "),
  ("NameBuiltinPseudo", "__FILE__ __LINE__".splitOn " ")
]

def wordsphp : List (String × List String) := [
  ("Keyword", "abstract and array as break case catch class clone const continue declare default do echo else elseif endif extends false final finally for foreach function global if implements interface match namespace new not null or private protected public require return static switch this throw trait true try use var virtual while yield list print die empty enddeclare endfor endforeach endswitch endwhile eval exit include include_once require_once xor parent".splitOn " "),
  ("NameConstant", "__class__ __dir__ __file__ __function__ __line__ __method__ __namespace__ __trait__".splitOn " ")
]

def wordslua : List (String × List String) := [
  ("OperatorWord", "and not or".splitOn " "),
  ("KeywordReserved", "break do else elseif end for function goto if in repeat return then until while".splitOn " "),
  ("KeywordConstant", "false nil true".splitOn " "),
  ("KeywordDeclaration", "local".splitOn " ")
]

def wordszig : List (String × List String) := [
  ("Keyword", "and asm break catch continue defer else enum fn for if or return struct suspend switch try union while anyframe anytype errdefer error nosuspend opaque orelse resume test unreachable".splitOn " "),
  ("KeywordType", "bool type void anyerror anyopaque c_char c_int c_long c_longdouble c_longlong c_short c_uint c_ulong c_ulonglong c_ushort comptime_float comptime_int f16 f32 f64 f80 f128 isize noreturn usize".splitOn " "),
  ("KeywordReserved", "const export extern inline pub var volatile addrspace align allowzero callconv comptime linksection noalias noinline packed threadlocal".splitOn " "),
  ("KeywordConstant", "false null true undefined".splitOn " ")
]

def wordsgroovy : List (String × List String) := [
  ("KeywordDeclaration", "abstract class const enum extends final implements interface native private protected public record static super synchronized throws trait transient volatile".splitOn " "),
  ("Keyword", "as assert break case catch continue default do else finally for goto if in instanceof new return switch this throw try while".splitOn " "),
  ("KeywordType", "boolean byte char def double float int long short var void".splitOn " "),
  ("KeywordConstant", "false null true".splitOn " "),
  ("KeywordNamespace", "import package".splitOn " ")
]

def wordsdart : List (String × List String) := [
  ("KeywordDeclaration", "abstract async await class const extends final get implements native operator set static typedef var with yield factory required sync".splitOn " "),
  ("Operator", "as".splitOn " "),
  ("Keyword", "assert break case catch continue default do else export finally for if import in is library new return super switch this throw try while part".splitOn " "),
  ("KeywordType", "bool double dynamic int void String Object num".splitOn " "),
  ("KeywordConstant", "false null true".splitOn " ")
]

def wordshaskell : List (String × List String) := [
  ("KeywordReserved", "case class data default deriving do else if import in infix instance let module of then type where family infixl infixr newtype foreign".splitOn " ")
]

def wordsr : List (String × List String) := [
  ("KeywordReserved", "break else for function if in next repeat return switch while".splitOn " "),
  ("KeywordConstant", "NULL TRUE FALSE NaN Inf NA NA_character_ NA_complex_ NA_integer_ NA_real_".splitOn " "),
  ("NameBuiltinPseudo", "T F".splitOn " ")
]

def wordsjulia : List (String × List String) := [
  ("Keyword", "begin break catch const continue do else elseif end export finally for function global if import in let module return struct try using where while baremodule isa local macro quote".splitOn " "),
  ("NameBuiltin", "false true missing nothing Inf NaN".splitOn " "),
  ("KeywordType", "String Int Bool BigInt Number Array Vector UInt Any Nothing Exception Union Dict Matrix Char Float16 Float32 Float64 Int8 Int16 Int32 Int64 Int128 UInt8 UInt16 UInt32 UInt64 UInt128 Integer AbstractString AbstractArray Real Symbol Tuple NamedTuple".splitOn " ")
]

def wordselixir : List (String × List String) := [
  ("Keyword", "after case catch do else end fn for if raise rescue super throw try while cond quote receive unless unquote unquote_splicing".splitOn " "),
  ("KeywordNamespace", "alias import require use".splitOn " "),
  ("OperatorWord", "and in not or when".splitOn " "),
  ("KeywordDeclaration", "def defp defmodule defmacro defdelegate defexception defimpl defmacrop defprotocol defstruct".splitOn " "),
  ("NameConstant", "false nil true".splitOn " ")
]

def wordsperl : List (String × List String) := [
  ("OperatorWord", "and eq not or ne lt gt le ge cmp".splitOn " "),
  ("Keyword", "case continue do else elsif for foreach if my new next no package redo require return sub then until use while print our last".splitOn " "),
  ("NameBuiltin", "defined delete each exec goto import int open ref select printf sprintf local shift unshift pop push join split chomp map grep sort keys values exists scalar die warn eval bless close read write system length time undef".splitOn " "),
  ("NameBuiltinPseudo", "STDERR".splitOn " ")
]

def wordssql : List (String × List String) := [
  ("Keyword", "add after alias and any as at begin by case checked class constructor continue data declare default defined delete do dynamic each else elsif end equals except exec external false final for from function get global go goto if implicit in infix into is lock match mod move new next no not null none object of on open operator or out public ref return select self set some static strict template then true type union until using volatile when where with option map nothing exception abort abs absolute access aggregate all alter analyze are asc assertion authorization avg before between both cascade cascaded cast catalog check collate column commit constraint constraints convert count create cross current current_date current_time current_timestamp current_user cursor database day deallocate desc describe distinct drop escape execute exists explain extract fetch first foreign full generated grant group having identity ignore ilike immediate index inner inout insert intersect isolation join key last lateral left length like limit localtimestamp lower max min minute natural nchar nullif offset only order outer precision prepare primary procedure recursive references replace restrict revoke right rollback rollup row rows schema second start sum table temporary timestamp to transaction trigger trim truncate unique unknown update upper user values view year".splitOn " "),
  ("NameBuiltin", "array boolean char decimal float int int8 integer real character bigint number binary bit blob date dec interval numeric serial smallint text varchar varying".splitOn " ")
]

end Chrom.ProgWords

