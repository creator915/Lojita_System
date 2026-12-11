import Delta.Types
import Delta.Cli
import Delta.Manual
import Delta.Runtime
import Delta.Config
import Delta.Render
import Delta.Completion
import Delta.Preview
namespace Delta.Main
open Delta.Types Delta.Runtime Delta.Cli

def terminalThemes :=
  let group := fun mode title =>
    title ++ " syntax themes:\n" ++ String.join ((lines Manual.themes).filterMap fun s =>
      if s.startsWith mode then some ("    " ++ drop s (String.length mode + 1) ++ "\n") else none) ++ "\n"
  group "light" "Light" ++ group "dark" "Dark" ++ "Use delta --show-syntax-themes to demo the themes.\n"

def usageError := "The main way to use delta is to configure it as the pager for git: see https://github.com/dandavison/delta#get-started. You can also use delta to diff two files: `delta file_A file_B`.\n"

def prepare : Prepare := fun a env cfg =>
  match Config.options a.opts env cfg with
  | .error msg => .inl {error := msg ++ "\n", code := 2}
  | .ok (c,warning) =>
    let c := {c with opts := ("clock-ns",(lookup env "time").getD "0") :: ("cwd",(lookup env "cwd").getD "/work") :: c.opts}
    let tty := lookup env "tty" == some "true"
    let c := {c with opts := ("terminal",toString tty)::c.opts}
    let query := if tty && !c.flag "light" && !c.flag "dark" && c.get "detect-dark-light" != "never" then "\x1b]10;?\x07\x1b]11;?\x07\x1b[c" else ""
    let warning := query ++ warning
    let done := fun s => Sum.inl ({out := s, error := warning} : Result)
    if c.has "generate-completion" then done (Completion.generate (c.get "generate-completion"))
    else if c.flag "show-colors" then done (Preview.showColors c)
    else if c.flag "show-config" then done (Config.display c)
    else if c.flag "list-syntax-themes" then done (if tty then terminalThemes else Manual.themes)
    else if c.flag "list-languages" then done Manual.languages
    else if c.flag "show-themes" then .inl {error := warning ++ "No themes found. Please see https://dandavison.github.io/delta/custom-themes.html.\n", code := 2}
    else
      let argv := if a.files.length == 2 then ["git","diff","--no-index","--color"] ++ words (c.get "diff-args") ++ ["--"] ++ a.files else []
      let pager := c.get "pager" ((lookup env "DELTA_PAGER").getD ((lookup env "BAT_PAGER").getD ((lookup env "PAGER").getD "less")))
      let dat := (lookup env "XDG_DATA_HOME").getD (((lookup env "HOME").getD ".") ++ "/.local/share")
      let hist := if c.flag "navigate" && c.get "paging" != "never" && pager.contains "less" then some (dat ++ "/delta", Config.navRegex c) else none
      let render := if c.flag "show-syntax-themes" then Preview.syntaxThemes c else Render.render c
      let paged := tty && pager.contains "less" && c.get "paging" != "never"
      if tty && c.flag "show-syntax-themes" then .inl {out := render "", error := warning, paged := true}
      else if tty && argv.isEmpty then .inl {error := warning ++ usageError, code := 2, paged, hist}
      else .inr (argv,fun s => {out := render s, error := warning, hist, paged})

def app := run prepare
end Delta.Main
