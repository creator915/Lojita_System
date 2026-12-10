import Style.Types
namespace Style.Catalog
open Style.Types

def descriptions : Fields := [
  ("slate", "Slate theme by Jody Ribton <jody@ribton.me>"),
  ("alphare", "A beige theme by Alphare"),
  ("ubuntu", "Ubuntu theme by lasers"),
  ("flat-gray", "flat gray based theme"),
  ("purple", "Purple theme by AAlakkad <http://aalakkad.me>"),
  ("archlinux", "Archlinux theme by okraits <http://okraits.de>"),
  ("default", "Default theme for i3wm <http://i3wm.org>"),
  ("debian", "Debian theme by lasers"),
  ("oceanic-next", "Theme by Valentin Weber inspired by voronianski (https://github.com/voronianski/oceanic-next-color-scheme)"),
  ("base16-tomorrow", "Base16 Tomorrow, by Chris Kempson (http://chriskempson.com)"),
  ("okraits", "A simple theme by okraits <http://okraits.de>"),
  ("icelines", "icelines theme by mbfraga"),
  ("solarized", "Solarized theme by lasers"),
  ("deep-purple", "Inspired by the Purple and Default themes. By jcpst <http://jcpst.com>"),
  ("tomorrow-night-80s", "Tomorrow Night 80s theme by jmfurlott <http://jmfurlott.com>"),
  ("seti", "seti theme by Jody Ribton - based on the seti Atom theme at https://atom.io/themes/seti-ui"),
  ("lime", "Lime theme by wei2912 <http://wei2912.github.io>, based on Archlinux theme by okraits <http://okraits.de>"),
  ("gruvbox", "Made by freeware-preacher <https://github.com/freeware-preacher> to match gruvbox by morhetz <https://github.com/morhetz>"),
  ("mate", "Theme for blending i3 into MATE")]

def listing : String :=
  let width := descriptions.foldl (fun w kv => max w kv.1.length) 0
  "\nAvailable themes:\n\n" ++ String.join (descriptions.map fun (name, desc) =>
    "  " ++ name ++ String.ofList (List.replicate (width - name.length) ' ') ++ " - " ++ desc ++ "\n")

private def assemble (bars clients : List String) : Theme := {
  bar := ["separator", "background", "statusline", "focused_workspace", "active_workspace",
          "inactive_workspace", "urgent_workspace"].zip bars
  client := ["focused", "focused_inactive", "unfocused", "urgent"].zip clients
}

-- The two supplied rendered-config fixtures specify these palettes, including case and spacing.
private def solarized : Theme := assemble
  ["#dc322f",
   "#002b36",
   "#268bd2",
   "#fdf6e3 #859900 #fdf6e3",
   "#fdf6e3 #6c71c4 #fdf6e3",
   "#586e75 #93a1a1 #002b36",
   "#d33682 #d33682 #fdf6e3"]
  ["#859900 #859900 #fdf6e3 #6c71c4",
   "#073642 #073642 #eee8d5 #6c71c4",
   "#073642 #073642 #93a1a1 #586e75",
   "#d33682 #d33682 #fdf6e3 #dc322f"]

private def purple : Theme := assemble
  ["#AAAAAA",
   "#222133",
   "#FFFFFF",
   "#664477 #664477 #cccccc ",
   "#DCCD69 #DCCD69 #181715 ",
   "#222133 #222133 #AAAAAA ",
   "#CE4045 #CE4045 #FFFFFF "]
  ["#664477 #664477 #cccccc #e7d8b1",
   "#e7d8b1 #e7d8b1 #181715 #A074C4",
   "#222133 #222133 #AAAAAA #A074C4",
   "#CE4045 #CE4045 #e7d8b1 #DCCD69"]

private def defaultTheme : Theme := assemble
  ["#666666", "#000000", "#ffffff", "#4c7899 #285577 #ffffff", "#333333 #5f676a #ffffff",
   "#333333 #222222 #888888", "#2f343a #900000 #ffffff"]
  ["#4c7899 #285577 #ffffff #2e9ef4", "#333333 #5f676a #ffffff #484e50",
   "#333333 #222222 #888888 #292d2e", "#2f343a #900000 #ffffff #900000"]

-- The remaining named schemes use role-based palette reconstructions where the
-- cleanroom materials provide a description but no rendered color table.
private def fromPalette (bg panel fg muted accent secondary urgent : String) : Theme :=
  let triple := fun a b c => String.intercalate " " [a,b,c]
  let focus := triple accent accent fg
  let active := triple panel secondary fg
  let inactive := triple panel bg muted
  let alert := triple urgent urgent fg
  assemble [muted,bg,fg,focus,active,inactive,alert]
    [focus ++ " " ++ secondary, active ++ " " ++ accent, inactive ++ " " ++ panel, alert ++ " " ++ accent]

private def colors : String → Theme
  | "solarized" => solarized
  | "purple" => purple
  | "slate" => fromPalette "#282c34" "#353b45" "#e4e7ec" "#90969f" "#526479" "#688297" "#b05c62"
  | "alphare" => fromPalette "#302d29" "#4b463e" "#e8e0cc" "#afa795" "#8b7856" "#a99b80" "#a44e4e"
  | "ubuntu" => fromPalette "#2c001e" "#3c2c36" "#ffffff" "#aea79f" "#dd4814" "#77216f" "#df382c"
  | "flat-gray" => fromPalette "#222222" "#333333" "#eeeeee" "#888888" "#555555" "#777777" "#aa4444"
  | "archlinux" => fromPalette "#222222" "#333333" "#ffffff" "#aaaaaa" "#1793d1" "#0088cc" "#cc3333"
  | "debian" => fromPalette "#161616" "#343434" "#ffffff" "#aaaaaa" "#a80030" "#d70a53" "#ef2929"
  | "oceanic-next" => fromPalette "#1b2b34" "#343d46" "#d8dee9" "#65737e" "#6699cc" "#5fb3b3" "#ec5f67"
  | "base16-tomorrow" => fromPalette "#ffffff" "#e0e0e0" "#4d4d4c" "#8e908c" "#4271ae" "#718c00" "#c82829"
  | "okraits" => fromPalette "#181818" "#333333" "#dddddd" "#888888" "#4c7899" "#5f676a" "#900000"
  | "icelines" => fromPalette "#17222c" "#293745" "#dfe8f0" "#7e8d99" "#43708b" "#72a2b9" "#ba5864"
  | "deep-purple" => fromPalette "#211d27" "#352c41" "#e7d8ed" "#aaa0b3" "#674477" "#825a94" "#ce4045"
  | "tomorrow-night-80s" => fromPalette "#2d2d2d" "#393939" "#cccccc" "#999999" "#6699cc" "#99cc99" "#f2777a"
  | "seti" => fromPalette "#151718" "#282a2b" "#d4d7d6" "#737d84" "#008bbd" "#55b5db" "#cd3f45"
  | "lime" => fromPalette "#222222" "#333333" "#ffffff" "#aaaaaa" "#669900" "#99cc00" "#cc3300"
  | "gruvbox" => fromPalette "#282828" "#3c3836" "#ebdbb2" "#a89984" "#458588" "#98971a" "#cc241d"
  | "mate" => fromPalette "#2d332a" "#3e4938" "#eeeeec" "#adbaa5" "#749348" "#87a556" "#ab4642"
  | _ => defaultTheme

def find (name : String) : Option Theme := do
  let d ← descriptions.lookup name
  return { colors name with name := name, description := d }

end Style.Catalog
