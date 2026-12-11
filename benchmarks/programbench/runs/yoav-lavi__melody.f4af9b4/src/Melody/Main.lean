import Melody.Types
import Melody.Compiler
import Melody.Atoms
import Melody.Quant
import Melody.Matcher
import Melody.Driver
import LojitaCtx.Posix.Program
namespace Melody.Main

def readers : Compiler.Readers where
  atomic := Atoms.parse
  quant s i := match Quant.parse s i with
    | .miss => .miss
    | .fault pos exp => .fault pos exp
    | .hit q next => .hit (Quant.applyQ q) next

def compile : String → Except String String := Compiler.compile readers

def app := Driver.app compile Matcher.test

end Melody.Main
