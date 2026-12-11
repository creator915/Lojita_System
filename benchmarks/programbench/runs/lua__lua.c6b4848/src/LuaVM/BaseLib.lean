import LuaVM.Types
import LuaVM.BaseCore
import LuaVM.BasePrims
import LuaVM.BaseCoroutine
import LuaVM.BaseDebug
namespace LuaVM.BaseLib

open LuaVM.Types

def globalNames : List String :=
  ["assert","error","pcall","xpcall","print","warn","select","type","tonumber","tostring",
   "next","ipairs","pairs","rawequal","rawget","rawlen","rawset","getmetatable","setmetatable","collectgarbage"]

def coroutineNames : List String :=
  ["create","resume","yield","wrap","close","status","running","isyieldable"]

def debugNames : List String :=
  ["debug","traceback","getregistry","getmetatable","setmetatable","getinfo","getlocal","setlocal",
   "getupvalue","setupvalue","upvalueid","upvaluejoin","getuservalue","setuservalue","gethook","sethook"]

def run (invoke : Invoke) (name : String) (args : List Val) : M (List Val) :=
  LuaVM.BaseCore.holdRoots [] args <|
  if name.startsWith "coroutine." || name.startsWith LuaVM.BaseCoroutine.wrapPrefix ||
      name.startsWith "(base.co." then
    LuaVM.BaseCoroutine.run invoke name args
  else if name.startsWith "debug." then LuaVM.BaseDebug.run invoke name args
  else LuaVM.BasePrims.run invoke name args

end LuaVM.BaseLib
