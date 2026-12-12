import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Oracle.PosixFunctor
import Ownership.PosixFunctor
import Ts.Types
import Ts.Commands
import Ts.Cli
import Ts.Host
import Ts.Compiler
import Ts.Wizard
import Ts.Palette
import Ts.Completion
import Ts.Files
import Ts.Config
import Ts.Ver
import Ts.Build
import Ts.InitRepo
import Ts.Native
import Ts.Gen
import Ts.Runtime
namespace Ts.Main
open Ts.Types Ts.Host LojitaCtx.Posix LojitaCtx.Oracle

def theme : J := .obj [("attribute", .obj [("color", .num "124"),
    ("italic", .bool true)]),
    ("comment", .obj [("color", .num "245"),
    ("italic", .bool true)]),
    ("constant", .num "94"),
    ("constant.builtin", .obj [("bold", .bool true),
    ("color", .num "94")]),
    ("constructor", .num "136"),
    ("embedded", .null),
    ("function", .num "26"),
    ("function.builtin", .obj [("bold", .bool true),
    ("color", .num "26")]),
    ("keyword", .num "56"),
    ("module", .num "136"),
    ("number", .obj [("bold", .bool true),
    ("color", .num "94")]),
    ("operator", .obj [("bold", .bool true),
    ("color", .num "239")]),
    ("property", .num "124"),
    ("property.builtin", .obj [("bold", .bool true),
    ("color", .num "124")]),
    ("punctuation", .num "239"),
    ("punctuation.bracket", .num "239"),
    ("punctuation.delimiter", .num "239"),
    ("punctuation.special", .num "239"),
    ("string", .num "28"),
    ("string.special", .num "30"),
    ("tag", .num "18"),
    ("type", .num "23"),
    ("type.builtin", .obj [("bold", .bool true),
    ("color", .num "23")]),
    ("variable", .num "252"),
    ("variable.builtin", .obj [("bold", .bool true),
    ("color", .num "252")]),
    ("variable.parameter", .obj [("color", .num "252"),
    ("underline", .bool true)])]

def initConfig (c : Ctx) : Out :=
  let home := c.getenv "HOME" c.cwd
  let base := c.getenv "XDG_CONFIG_HOME" (join home ".config")
  let xdg := if base.startsWith "/" then base else join home ".config"
  let file := join xdg "tree-sitter/config.json"
  let legacy := join home ".tree-sitter/config.json"
  let path := match c.env.lookup "TREE_SITTER_DIR" with
    | some d => join d "config.json"
    | none => if !c.exists file && c.exists legacy then legacy else file
  let dirs := ["github","src","source","projects","dev","git"].map (fun d => J.str (join home d))
  let cfg := J.obj [("parser-directories", .arr dirs), ("theme", theme)]
  if c.exists path then error ("Remove your existing config file first: " ++ path)
  else {stderr := "Saved initial configuration to " ++ path ++ "\n", writes := [(path, cfg.pretty)]}

def run (c : Ctx) : Out :=
  match c.cmd with
  | "init-config" => initConfig c
  | "complete" => Completion.run c
  | "generate" => Gen.run c
  | "init" => InitRepo.run c
  | "build" | "playground" => Build.run c
  | "version" => Ver.run c
  | "dump-languages" => Config.run c
  | _ => Runtime.run c

def app :=
  (PosixMachine.ofFree initial).bind fun (c,args) =>
    (PosixMachine.doneOr (A := Out) <| match Cli.parse c args with
      | .error o => .inl (Palette.colorize c args o)
      | .ok x => .inr <| (context x).bind fun ctx =>
        (PosixMachine.doneOr (A := Option Out) <|
          if ctx.cmd == "init" && ctx.tty && !ctx.exists (join (ctx.get "grammar-path") "tree-sitter.json")
          then .inr ((Wizard.start ctx).map some)
          else .inl none).bind fun result =>
            PosixMachine.doneOr <| match result, Compiler.plan ctx with
            | some out, _ => .inl out
            | none, none => .inl (run ctx)
            | none, some job => .inr (Compiler.compile job)).bind emit

end Ts.Main
