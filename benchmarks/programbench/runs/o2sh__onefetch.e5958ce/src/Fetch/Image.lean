import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Oracle.PosixFunctor
import Fetch.SystemIO
import Fetch.Types
import Fetch.Png
namespace Fetch.Image
open Fetch.SystemIO Fetch.Types LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle

def byteHex (b : UInt8) : String :=
  let tab := "0123456789ABCDEF".toList
  String.ofList [tab[b.toNat / 16]!,tab[b.toNat % 16]!]

def formatError (fmt msg : String) :=
  "0: Format error decoding " ++ fmt ++ ": " ++ msg ++ "\n    1: " ++ msg

def imageError (path : String) (bytes : Bytes) : String :=
  let parts := ((path.splitOn "/").getLast?.getD "").splitOn "."
  let ext := if parts.length < 2 then "" else parts.getLast?.getD ""
  match ext.toLower with
  | "png" =>
    if bytes.length < 4 then "unexpected end of file"
    else if !([137,80,78,71,13,10,26,10] : Bytes).isPrefixOf bytes then
      formatError "Png" "Invalid PNG signature."
    else match Png.chunks bytes with
      | .ok _ => ""
      | .error e => if e == "unexpected end of file" then e else formatError "Png" e
  | "jpg" | "jpeg" | "jfif" =>
    if bytes.length < 2 then formatError "Jpeg" "I/O errors Generic I/O error: Cannot satisfy read\n       "
    else if ([255,216] : Bytes).isPrefixOf bytes then ""
    else formatError "Jpeg" ("Error parsing image. Illegal start bytes:" ++ String.join ((bytes.take 2).map byteHex))
  | "webp" =>
    if (b "RIFF").isPrefixOf bytes then ""
    else formatError "WebP" "Invalid Chunk header: [52, 49, 46, 46]"
  | "gif" | "bmp" | "ico" | "tiff" | "tga" | "avif" =>
    "The image format " ++ ext.toLower.capitalize ++ " is not supported"
  | "" => "The image format could not be determined"
  | _ => "The file extension `.\"" ++ ext ++ "\"` was not recognized as an image format"

def check (ctx : Context) (o : Options) :=
  let path := o.image
  let fail := fun msg => Except.error (α := String) ("Error: Could not load the image file at '" ++ path ++ "'\n\nCaused by:\n    " ++ msg ++ "\n")
  (PosixMachine.ofFree (stat path)).bind fun st =>
    PosixMachine.doneOr (A := Except String String) <| if path.isEmpty then .inl (.ok "") else
      match st with
      | none => .inl (fail "No such file or directory (os error 2)")
      | some {kind := .directory, ..} => .inl (fail "Is a directory (os error 21)")
      | some {kind := .regular, ..} =>
        .inr <| (FsLib.readFileAll hIo hFs (b path)).map fun data =>
          let data := val data []
          let err := imageError path data
          if !err.isEmpty then fail err else
          if !o.protocol.isEmpty && (!o.format.isEmpty || o.noArt) then .ok "" else
          if ctx.tty then
            let proto := if !o.protocol.isEmpty then o.protocol else if ctx.env.lookup "TERM_PROGRAM" == some "iTerm.app" then "iterm" else "kitty"
            if o.noArt || !o.format.isEmpty then .ok ""
            else if Png.signature.isPrefixOf data then
              match Png.chunks data with
              | .ok img => .ok (Png.sendImage proto img)
              | .error e => fail e
            else .ok ("\x1b]1337;File=inline=1:" ++ Png.base64 data ++ "\x07")
          else
            .error ("Error: Failed to " ++ (if o.protocol.isEmpty then "recieve terminal attibutes" else "render image") ++
              "\n\nCaused by:\n    Inappropriate ioctl for device (os error 25)\n")
      | _ => .inl (fail "The image format could not be determined")

end Fetch.Image
