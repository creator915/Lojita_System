import Chrom.Types
import Chrom.ProgGo
import Chrom.ProgPython
import Chrom.ProgJS
import Chrom.ProgC
import Chrom.ProgJava
import Chrom.ProgRust
import Chrom.ProgFamily
namespace Chrom.Prog

def lex (lang src : String) : List Chrom.Types.Tok :=
  match lang.toLower with
  | "go" | "golang" => Chrom.ProgGo.lex src
  | "python" | "python 3" | "python3" | "py" => Chrom.ProgPython.lex false src
  | "python 2" | "python2" | "py2" => Chrom.ProgPython.lex true src
  | "javascript" | "js" | "jsx" => Chrom.ProgJS.lex false src
  | "typescript" | "ts" | "tsx" => Chrom.ProgJS.lex true src
  | "c" => Chrom.ProgC.lex false src
  | "objective-c" | "objectivec" | "objc" => Chrom.ProgC.lexObj src
  | "c++" | "cpp" => Chrom.ProgC.lex true src
  | "java" => Chrom.ProgJava.lex src
  | "rust" => Chrom.ProgRust.lex src
  | "plaintext" | "text" | "fallback" => if src.isEmpty then [] else [⟨"Text",src⟩]
  | langName => Chrom.ProgFamily.lex langName src

end Chrom.Prog

