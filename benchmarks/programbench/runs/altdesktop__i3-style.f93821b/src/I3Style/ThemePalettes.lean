import I3Style.Types
namespace I3Style.ThemePalettes
open I3Style.Types

private def mkTheme (about focused focusInactive unfocused urgent : String)
    (sep bg status focusedWs activeWs inactiveWs urgentWs : String) : Theme where
  description := about
  client := [("client.focused", focused), ("client.focused_inactive", focusInactive),
    ("client.unfocused", unfocused), ("client.urgent", urgent)]
  bar := [("separator", sep), ("background", bg), ("statusline", status),
    ("focused_workspace", focusedWs), ("active_workspace", activeWs),
    ("inactive_workspace", inactiveWs), ("urgent_workspace", urgentWs)]

-- These two rows of the catalog are transcribed from the supplied output,
-- including case and the terminal blanks in purple's workspace arguments.
private def solarized := mkTheme "Solarized theme by lasers"
  "#859900 #859900 #fdf6e3 #6c71c4" "#073642 #073642 #eee8d5 #6c71c4"
  "#073642 #073642 #93a1a1 #586e75" "#d33682 #d33682 #fdf6e3 #dc322f"
  "#dc322f" "#002b36" "#268bd2" "#fdf6e3 #859900 #fdf6e3" "#fdf6e3 #6c71c4 #fdf6e3"
  "#586e75 #93a1a1 #002b36" "#d33682 #d33682 #fdf6e3"

private def purple := mkTheme "Purple theme by AAlakkad <http://aalakkad.me>"
  "#664477 #664477 #cccccc #e7d8b1" "#e7d8b1 #e7d8b1 #181715 #A074C4"
  "#222133 #222133 #AAAAAA #A074C4" "#CE4045 #CE4045 #e7d8b1 #DCCD69"
  "#AAAAAA" "#222133" "#FFFFFF" "#664477 #664477 #cccccc " "#DCCD69 #DCCD69 #181715 "
  "#222133 #222133 #AAAAAA " "#CE4045 #CE4045 #FFFFFF "

-- Traditional four-column i3 window defaults (the shape used by the fixtures).
private def defaultTheme := mkTheme "Default theme for i3wm <http://i3wm.org>"
  "#4c7899 #285577 #ffffff #2e9ef4" "#333333 #5f676a #ffffff #484e50"
  "#333333 #222222 #888888 #292d2e" "#2f343a #900000 #ffffff #900000"
  "#666666" "#000000" "#ffffff" "#4c7899 #285577 #ffffff" "#333333 #5f676a #ffffff"
  "#333333 #222222 #888888" "#2f343a #900000 #ffffff"

-- Base16 Tomorrow's light palette, using the conventional Base16 i3 roles:
-- focused = base05/base0D/base00/base0D; urgent = base08/base08/base00/base08.
private def tomorrow := mkTheme "Base16 Tomorrow, by Chris Kempson (http://chriskempson.com)"
  "#4d4d4c #4271ae #ffffff #4271ae" "#e0e0e0 #e0e0e0 #4d4d4c #8e908c"
  "#e0e0e0 #ffffff #4d4d4c #e0e0e0" "#c82829 #c82829 #ffffff #c82829"
  "#e0e0e0" "#ffffff" "#4d4d4c" "#4d4d4c #4271ae #ffffff" "#4d4d4c #8e908c #ffffff"
  "#8e908c #e0e0e0 #4d4d4c" "#c82829 #c82829 #ffffff"

-- Non-fixture assignments are reconstructions, not transcriptions.
private def scheme (about : String) (base panel dim fg focus onFocus active urgent onUrgent : String) : Theme :=
  let row := String.intercalate " "
  mkTheme about
    (row [focus, focus, onFocus, active]) (row [panel, panel, fg, dim])
    (row [panel, base, dim, panel]) (row [urgent, urgent, onUrgent, urgent])
    dim base fg (row [focus, focus, onFocus]) (row [panel, active, onFocus])
    (row [panel, base, dim]) (row [urgent, urgent, onUrgent])

def builtin : String → Option Theme
  | "solarized" => some solarized
  | "purple" => some purple
  | "default" => some defaultTheme
  | "base16-tomorrow" => some tomorrow
  | "tomorrow-night-80s" => some (scheme "Tomorrow Night 80s theme by jmfurlott <http://jmfurlott.com>"
      "#2d2d2d" "#393939" "#999999" "#cccccc" "#6699cc" "#2d2d2d" "#99cc99" "#f2777a" "#2d2d2d")
  | "oceanic-next" => some (scheme "Theme by Valentin Weber inspired by voronianski (https://github.com/voronianski/oceanic-next-color-scheme)"
      "#1b2b34" "#343d46" "#65737e" "#c0c5ce" "#6699cc" "#1b2b34" "#5fb3b3" "#ec5f67" "#1b2b34")
  | "gruvbox" => some (scheme "Made by freeware-preacher <https://github.com/freeware-preacher> to match gruvbox by morhetz <https://github.com/morhetz>"
      "#282828" "#3c3836" "#928374" "#ebdbb2" "#b8bb26" "#282828" "#83a598" "#cc241d" "#fbf1c7")
  | "seti" => some (scheme "seti theme by Jody Ribton - based on the seti Atom theme at https://atom.io/themes/seti-ui"
      "#151718" "#282a2b" "#808c92" "#d4d7d6" "#4f99d3" "#ffffff" "#805fa9" "#cd3f45" "#ffffff")
  | "archlinux" => some (scheme "Archlinux theme by okraits <http://okraits.de>"
      "#222222" "#333333" "#888888" "#ffffff" "#1793d1" "#ffffff" "#34617c" "#b3312d" "#ffffff")
  | "lime" => some (scheme "Lime theme by wei2912 <http://wei2912.github.io>, based on Archlinux theme by okraits <http://okraits.de>"
      "#222222" "#333333" "#888888" "#ffffff" "#a4c400" "#151515" "#71832d" "#b3312d" "#ffffff")
  | "ubuntu" => some (scheme "Ubuntu theme by lasers"
      "#2c001e" "#3c2133" "#aea79f" "#ffffff" "#dd4814" "#ffffff" "#772953" "#c7162b" "#ffffff")
  | "debian" => some (scheme "Debian theme by lasers"
      "#211b1e" "#342e31" "#aea8aa" "#ffffff" "#a80030" "#ffffff" "#71515c" "#d70751" "#ffffff")
  | "mate" => some (scheme "Theme for blending i3 into MATE"
      "#30332c" "#41473c" "#99a58c" "#eeeeec" "#78994b" "#ffffff" "#587038" "#a40000" "#ffffff")
  | "slate" => some (scheme "Slate theme by Jody Ribton <jody@ribton.me>"
      "#262b32" "#343c46" "#8593a0" "#d4dce4" "#536b80" "#ffffff" "#445764" "#ae5357" "#ffffff")
  | "alphare" => some (scheme "A beige theme by Alphare"
      "#e6ddc9" "#cfc4ad" "#716859" "#403a32" "#a89576" "#25221d" "#c3b494" "#a4423b" "#fff6e1")
  | "flat-gray" => some (scheme "flat gray based theme"
      "#252525" "#383838" "#888888" "#dddddd" "#5f5f5f" "#ffffff" "#494949" "#a95050" "#ffffff")
  | "okraits" => some (scheme "A simple theme by okraits <http://okraits.de>"
      "#202020" "#323232" "#888888" "#eeeeee" "#466780" "#ffffff" "#43525e" "#963c3c" "#ffffff")
  | "icelines" => some (scheme "icelines theme by mbfraga"
      "#18232d" "#2a3845" "#899da9" "#dcebf1" "#72a6c4" "#14202a" "#92bebb" "#c96571" "#ffffff")
  | "deep-purple" => some (scheme "Inspired by the Purple and Default themes. By jcpst <http://jcpst.com>"
      "#221b2c" "#382c48" "#a79cb4" "#e7d8ef" "#583c72" "#ffffff" "#725789" "#b34259" "#ffffff")
  | _ => none

end I3Style.ThemePalettes
