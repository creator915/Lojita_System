import Elfcat.Types
namespace Elfcat.Info

open Elfcat.Types

def architecture : Nat → String
  | 0 => "None"
  | 1 => "AT&T WE 32100"
  | 2 => "SPARC"
  | 3 => "x86"
  | 4 => "Motorolla 68000"
  | 5 => "Motorolla 88000"
  | 6 => "Intel MCU"
  | 7 => "Intel 80860"
  | 8 => "MIPS"
  | 9 => "IBM System/370"
  | 10 => "MIPS RS3000 little-endian"
  | 14 => "HP PA-RISC"
  | 19 => "Intel 80960"
  | 20 => "PowerPC"
  | 21 => "PowerPC 64-bit"
  | 22 => "S390"
  | 40 => "ARM Aarch32"
  | 50 => "Itanium IA-64"
  | 62 => "x86-64"
  | 183 => "ARM Aarch64"
  | 190 => "CUDA"
  | 224 => "AMDGPU"
  | 243 => "RISC-V"
  | n => "Unknown: " ++ toString n

def objectType : Nat → String
  | 0 => "None (NONE)"
  | 1 => "Relocatable object file (REL)"
  | 2 => "Executable file (EXEC)"
  | 3 => "Shared object file (DYN)"
  | 4 => "Core file (CORE)"
  | 65024 => "Environment-specific use"
  | 65279 => "Environment-specific use"
  | 65280 => "Processor-specific use"
  | 65535 => "Processor-specific use"
  | n => "Unknown " ++ toString n

def abiName : Nat → String
  | 0 => "SysV"
  | 1 => "HP-UX"
  | 2 => "NetBSD"
  | 3 => "Linux"
  | 4 => "Hurd"
  | 6 => "Solaris"
  | 7 => "AIX"
  | 8 => "IRIX"
  | 9 => "FreeBSD"
  | 10 => "Tru64"
  | 11 => "Modesto"
  | 12 => "OpenBSD"
  | 13 => "OpenVMS"
  | 255 => "Standalone"
  | n => "Unknown: " ++ toString n

def tenthRounded (n d : Nat) : Nat :=
  let q := (10*n) / d
  let r := (10*n) % d
  if r*2 > d || (r*2 == d && q%2 == 1) then q+1 else q

def showSize (n : Nat) : String :=
  let exactSize := toString n ++ " B"
  if n < 1024 then exactSize else
  let (d,u) := if n < 1024^2 then (1024, "KiB")
    else if n < 1024^3 then (1024^2, "MiB")
    else if n < 1024^4 then (1024^3, "GiB")
    else (1024^4, "TiB")
  let q := tenthRounded n d
  toString (q / 10) ++ "." ++ toString (q % 10) ++ " " ++ u ++ " (" ++ exactSize ++ ")"

def row (cls label value : String) : String :=
  "      <tr class='fileinfo_" ++ cls ++ "'> <td>" ++ label ++ ":</td> <td>" ++ value ++ "</td> </tr>\n"

def num (v : Nat) : String := "<span class='number' title='" ++ toString v ++ "'>0x" ++ hex v ++ "</span>"

def tableNum (field : String) (v : Nat) : String :=
  "<span title='0x" ++ hex v ++ "' class='number fileinfo_e_" ++ field ++ "'>" ++ toString v ++ "</span>"

def describeTable (k : String) (count entsize off : Nat) : String :=
  tableNum (k ++ "num") count ++ " * " ++ tableNum (k ++ "entsize") entsize ++
    " @ " ++ tableNum (k ++ "off") off

def labelText (s : String) : String := s.replace "<" "&lt;"

def render (name : String) (e : Elf) : String :=
  let ver := getByte e.bytes 6
  let abi := getByte e.bytes 7
  let abiv := getByte e.bytes 8
  "    <table>\n" ++
    row "file_name" "File name" (labelText name) ++
    row "file_size" "File size" (showSize e.bytes.size) ++
    row "class" "Object class" (if e.is64 then "64-bit" else "32-bit") ++
    row "data" "Data encoding" (if e.bigEndian then "Big endian" else "Little endian") ++
    (if ver == 1 then "" else row "ver" "Uncommon version(!)" (toString ver)) ++
    row "abi" (if abi == 0 then "ABI" else "Uncommon ABI(!)") (abiName abi) ++
    (if abi != 0 then row "abi_ver" "ABI version" (toString abiv)
     else if abiv != 0 then row "abi_ver" "Uncommon ABI version(!)" (toString abiv) else "") ++
    row "e_type" "Type" (objectType e.kind) ++
    row "e_machine" "Architecture" (architecture e.machine) ++
    row "e_entry" "Entrypoint" (num e.entry) ++
    row "ph" "Program headers" (describeTable "ph" e.phnum e.phentsize e.phoff) ++
    row "sh" "Section headers" (describeTable "sh" e.shnum e.shentsize e.shoff) ++
    (if e.flags == 0 then "" else row "e_flags" "Flags" ("0x" ++ hex e.flags)) ++
    "    </table>\n"

def connect (src dst : String) : String := "      connect('." ++ src ++ "', '." ++ dst ++ "');\n"

def connections (e : Elf) : String := Id.run do
  let mut out := ""
  for i in [:e.ph.size] do
    out := out ++ connect ("bin_phdr" ++ toString i ++ " > .p_offset") ("bin_segment" ++ toString i)
  for i in [:e.sh.size] do
    let hdr := "bin_shdr" ++ toString i
    out := out ++ connect (hdr ++ " > .sh_offset") ("bin_section" ++ toString i)
    let sh := e.sh[i]!
    if sh.link != 0 then
      out := out ++ connect (hdr ++ " > .sh_link") ("bin_shdr" ++ toString sh.link)
  return out

end Elfcat.Info
