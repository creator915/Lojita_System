import Elfcat.Types
namespace Elfcat.Summary

open Elfcat.Types

private def abiName : Nat → String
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

private def typeName : Nat → String
  | 0 => "None (NONE)"
  | 1 => "Relocatable object file (REL)"
  | 2 => "Executable file (EXEC)"
  | 3 => "Shared object file (DYN)"
  | 4 => "Core file (CORE)"
  | 0xfe00 | 0xfeff => "Environment-specific use"
  | 0xff00 | 0xffff => "Processor-specific use"
  | n => "Unknown " ++ toString n

private def machineName : Nat → String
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

private def fileSize (n : Nat) : String :=
  if n < 1024 then humanSize n else humanSize n ++ " (" ++ toString n ++ " B)"

-- The value can contain renderer-generated spans. Escape the filename at its
-- point of insertion; every other value is static text or a formatted Nat.
private def row (key label value : String) : String :=
  "      <tr class='fileinfo_" ++ key ++ "'> <td>" ++ label ++ ":</td> <td>" ++ value ++ "</td> </tr>\n"

private def abiRows (h : Header) : String :=
  let common := h.abi == 0
  row "abi" (if common then "ABI" else "Uncommon ABI(!)") (abiName h.abi) ++
    (if common && h.abiVersion == 0 then "" else
      row "abi_ver" (if common then "Uncommon ABI version(!)" else "ABI version") (toString h.abiVersion))

private def entrySpan (entry : Nat) : String :=
  "<span class='number' title='" ++ toString entry ++ "'>" ++ hex0 entry ++ "</span>"

private def headersRow (key label : String) (num entsize off : Nat) : String :=
  let span (field : String) (n : Nat) :=
    "<span title='" ++ hex0 n ++ "' class='number fileinfo_e_" ++ key ++ field ++ "'>" ++ toString n ++ "</span>"
  row key label (span "num" num ++ " * " ++ span "entsize" entsize ++ " @ " ++ span "off" off)

def summary (name : String) (e : Elfcat.Types.Elf) : String :=
  let h := e.h
  String.join [
    "    <table>\n",
    row "file_name" "File name" (literalText name),
    row "file_size" "File size" (fileSize e.bytes.size),
    row "class" "Object class" (if h.wide then "64-bit" else "32-bit"),
    row "data" "Data encoding" (if h.big then "Big endian" else "Little endian"),
    if h.identVersion == 1 then "" else row "ver" "Uncommon version(!)" (toString h.identVersion),
    abiRows h,
    row "e_type" "Type" (typeName h.typ),
    row "e_machine" "Architecture" (machineName h.machine),
    row "e_entry" "Entrypoint" (entrySpan h.entry),
    headersRow "ph" "Program headers" h.phnum h.phentsize h.phoff,
    headersRow "sh" "Section headers" h.shnum h.shentsize h.shoff,
    if h.flags == 0 then "" else row "e_flags" "Flags" (hex0 h.flags),
    "    </table>\n"
  ]

end Elfcat.Summary
