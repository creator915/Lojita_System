import Srgn.Types
namespace Srgn.FileLanguage
open Srgn.Types

private def canon (key : String) : String :=
  match key.toLower with
  | "py" => "python"
  | "rs" => "rust"
  | "ts" => "typescript"
  | "js" => "javascript"
  | "cs" | "c#" | "c-sharp" | "c_sharp" => "csharp"
  | "c++" => "cpp"
  | "golang" => "go"
  | "terraform" | "tf" => "hcl"
  | "sh" | "shell" => "bash"
  | other => other

def families (cfg : Config) : List String :=
  (cfg.langs.map (fun s => canon s.lang)).eraseDups

-- The first dot of a dotfile is not its extension separator.
private def extension (name : String) : String :=
  match (name.splitOn ".").reverse with
  | ext :: stem :: rest => if stem.isEmpty && rest.isEmpty then "" else ext
  | _ => ""

private def ofExtension (ext : String) : String → Bool
  | "c" => ["c", "h"].contains ext
  | "cpp" => ["C", "cc", "cpp", "cxx", "h", "hh", "hpp", "hxx"].contains ext
  | "csharp" => ext == "cs"
  | "go" => ext == "go"
  | "hcl" => ["hcl", "tf"].contains ext
  | "python" => ext == "py"
  | "rust" => ext == "rs"
  | "typescript" => ["ts", "tsx"].contains ext
  | "javascript" => ["js", "jsx", "cjs", "mjs"].contains ext
  | "bash" => ["sh", "bash", "bats"].contains ext
  | _ => false

def named (langs : List String) (name : String) : Bool :=
  let ext := extension name
  langs.any (ofExtension ext)

def mayUseShebang (langs : List String) : Bool :=
  langs.contains "python"

private def baseName (s : String) : String := (s.splitOn "/").getLastD s

-- Only extensionless Python scripts use interpreter detection. A direct path
-- must end in the interpreter name; env consumes the immediately following word.
def shebang (langs : List String) (firstLine : String) : Bool := Id.run do
  if !langs.contains "python" || !firstLine.startsWith "#!" then return false
  let body := ((firstLine.drop 2).toString.dropWhile (· == ' ')).toString
  let fields := body.splitOn " "
  let exe := if baseName (fields.head?.getD "") == "env" then fields[1]?.getD "" else baseName body
  return ["python", "python3"].contains exe

end Srgn.FileLanguage
