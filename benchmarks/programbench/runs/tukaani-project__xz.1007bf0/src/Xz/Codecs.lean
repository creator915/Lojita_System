import Xz.Types
import Xz.Frame
import Xz.Encode
import Xz.Decode
import Xz.Filters
namespace Xz.Codecs
open Xz.Types
def effective (c : Config) : Config := { c with dictSize := dictionary c }
def errorName (s : String) :=
  if s.startsWith "truncated " || s == "missing LZMA2 properties" || s == "missing LZMA2 end marker" then eofMsg else failure
def codec : Frame.Codec := {
  enc1 := fun c => Encode.lzma1 (effective c)
  enc2 := fun c => Encode.lzma2 (effective c)
  dec1 := fun c d n => (Decode.decodeMember (effective c) d n).mapError (fun (msg,out) => (errorName msg,out))
  dec2 := fun c d off => (Decode.decodeStreamAt (effective c) d off).mapError (fun (msg,out) => (errorName msg,out))
  check := Filters.checkBytes
  transform := fun enc f d => Filters.applyFilter enc f d
  inversePrefix := fun d f => Filters.applyFilter false f d false
}
end Xz.Codecs
