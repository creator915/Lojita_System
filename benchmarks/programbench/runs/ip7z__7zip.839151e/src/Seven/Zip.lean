import LojitaCtx.Posix.Types
import Seven.Types
import Seven.Flate
import Seven.ZipMeta
import Seven.ZipRead
import Seven.ZipWrite
namespace Seven.Zip
open LojitaCtx.Posix Seven.Types

def decode (name : String) (bs : Bytes) (o : Options) : Except String Archive :=
  Seven.ZipRead.decode name bs o

def encode (es : List Entry) (o : Options) : Except String Bytes :=
  Seven.ZipWrite.encode es o

def encodeSecure (es : List Entry) (o : Options) (random : Bytes) : Except String Bytes :=
  Seven.ZipWrite.encodeSecure es o random

def slt (e : Entry) : List (String × String) := Seven.ZipMeta.slt e

end Seven.Zip
