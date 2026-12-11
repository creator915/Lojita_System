#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/LuaVM"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/Types.olean" -c "$B/c/LuaVM_Types.c" "src/LuaVM/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_Types.c" -o "$B/o/LuaVM_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/Number.olean" -c "$B/c/LuaVM_Number.c" "src/LuaVM/Number.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_Number.c" -o "$B/o/LuaVM_Number.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/StrBase.olean" -c "$B/c/LuaVM_StrBase.c" "src/LuaVM/StrBase.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_StrBase.c" -o "$B/o/LuaVM_StrBase.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/ProcCmd.olean" -c "$B/c/LuaVM_ProcCmd.c" "src/LuaVM/ProcCmd.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_ProcCmd.c" -o "$B/o/LuaVM_ProcCmd.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/Init.olean" -c "$B/c/LuaVM_Init.c" "src/LuaVM/Init.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_Init.c" -o "$B/o/LuaVM_Init.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/Chunk.olean" -c "$B/c/LuaVM_Chunk.c" "src/LuaVM/Chunk.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_Chunk.c" -o "$B/o/LuaVM_Chunk.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/ChunkLift.olean" -c "$B/c/LuaVM_ChunkLift.c" "src/LuaVM/ChunkLift.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_ChunkLift.c" -o "$B/o/LuaVM_ChunkLift.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/ModuleLib.olean" -c "$B/c/LuaVM_ModuleLib.c" "src/LuaVM/ModuleLib.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_ModuleLib.c" -o "$B/o/LuaVM_ModuleLib.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/Cli.olean" -c "$B/c/LuaVM_Cli.c" "src/LuaVM/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_Cli.c" -o "$B/o/LuaVM_Cli.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/Driver.olean" -c "$B/c/LuaVM_Driver.c" "src/LuaVM/Driver.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_Driver.c" -o "$B/o/LuaVM_Driver.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/BaseCore.olean" -c "$B/c/LuaVM_BaseCore.c" "src/LuaVM/BaseCore.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_BaseCore.c" -o "$B/o/LuaVM_BaseCore.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/EvalBase.olean" -c "$B/c/LuaVM_EvalBase.c" "src/LuaVM/EvalBase.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_EvalBase.c" -o "$B/o/LuaVM_EvalBase.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/BaseLower.olean" -c "$B/c/LuaVM_BaseLower.c" "src/LuaVM/BaseLower.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_BaseLower.c" -o "$B/o/LuaVM_BaseLower.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/BaseCoroutine.olean" -c "$B/c/LuaVM_BaseCoroutine.c" "src/LuaVM/BaseCoroutine.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_BaseCoroutine.c" -o "$B/o/LuaVM_BaseCoroutine.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/BaseInspect.olean" -c "$B/c/LuaVM_BaseInspect.c" "src/LuaVM/BaseInspect.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_BaseInspect.c" -o "$B/o/LuaVM_BaseInspect.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/BaseDebug.olean" -c "$B/c/LuaVM_BaseDebug.c" "src/LuaVM/BaseDebug.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_BaseDebug.c" -o "$B/o/LuaVM_BaseDebug.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/Trace.olean" -c "$B/c/LuaVM_Trace.c" "src/LuaVM/Trace.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_Trace.c" -o "$B/o/LuaVM_Trace.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/EvalClose.olean" -c "$B/c/LuaVM_EvalClose.c" "src/LuaVM/EvalClose.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_EvalClose.c" -o "$B/o/LuaVM_EvalClose.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/EvalOps.olean" -c "$B/c/LuaVM_EvalOps.c" "src/LuaVM/EvalOps.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_EvalOps.c" -o "$B/o/LuaVM_EvalOps.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/EvalExpr.olean" -c "$B/c/LuaVM_EvalExpr.c" "src/LuaVM/EvalExpr.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_EvalExpr.c" -o "$B/o/LuaVM_EvalExpr.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/EvalStmt.olean" -c "$B/c/LuaVM_EvalStmt.c" "src/LuaVM/EvalStmt.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_EvalStmt.c" -o "$B/o/LuaVM_EvalStmt.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/Lexer.olean" -c "$B/c/LuaVM_Lexer.c" "src/LuaVM/Lexer.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_Lexer.c" -o "$B/o/LuaVM_Lexer.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/ParseCore.olean" -c "$B/c/LuaVM_ParseCore.c" "src/LuaVM/ParseCore.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_ParseCore.c" -o "$B/o/LuaVM_ParseCore.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/ParseExpr.olean" -c "$B/c/LuaVM_ParseExpr.c" "src/LuaVM/ParseExpr.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_ParseExpr.c" -o "$B/o/LuaVM_ParseExpr.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/ParseStmt.olean" -c "$B/c/LuaVM_ParseStmt.c" "src/LuaVM/ParseStmt.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_ParseStmt.c" -o "$B/o/LuaVM_ParseStmt.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/Parser.olean" -c "$B/c/LuaVM_Parser.c" "src/LuaVM/Parser.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_Parser.c" -o "$B/o/LuaVM_Parser.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/FileArgs.olean" -c "$B/c/LuaVM_FileArgs.c" "src/LuaVM/FileArgs.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_FileArgs.c" -o "$B/o/LuaVM_FileArgs.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/FileTime.olean" -c "$B/c/LuaVM_FileTime.c" "src/LuaVM/FileTime.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_FileTime.c" -o "$B/o/LuaVM_FileTime.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/MathTableArgs.olean" -c "$B/c/LuaVM_MathTableArgs.c" "src/LuaVM/MathTableArgs.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_MathTableArgs.c" -o "$B/o/LuaVM_MathTableArgs.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/MathTableAccess.olean" -c "$B/c/LuaVM_MathTableAccess.c" "src/LuaVM/MathTableAccess.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_MathTableAccess.c" -o "$B/o/LuaVM_MathTableAccess.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/MathTableSort.olean" -c "$B/c/LuaVM_MathTableSort.c" "src/LuaVM/MathTableSort.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_MathTableSort.c" -o "$B/o/LuaVM_MathTableSort.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/FileStore.olean" -c "$B/c/LuaVM_FileStore.c" "src/LuaVM/FileStore.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_FileStore.c" -o "$B/o/LuaVM_FileStore.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/DumpBase.olean" -c "$B/c/LuaVM_DumpBase.c" "src/LuaVM/DumpBase.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_DumpBase.c" -o "$B/o/LuaVM_DumpBase.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/DumpOps.olean" -c "$B/c/LuaVM_DumpOps.c" "src/LuaVM/DumpOps.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_DumpOps.c" -o "$B/o/LuaVM_DumpOps.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/DumpExpr.olean" -c "$B/c/LuaVM_DumpExpr.c" "src/LuaVM/DumpExpr.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_DumpExpr.c" -o "$B/o/LuaVM_DumpExpr.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/DumpStmt.olean" -c "$B/c/LuaVM_DumpStmt.c" "src/LuaVM/DumpStmt.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_DumpStmt.c" -o "$B/o/LuaVM_DumpStmt.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/ProcFds.olean" -c "$B/c/LuaVM_ProcFds.c" "src/LuaVM/ProcFds.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_ProcFds.c" -o "$B/o/LuaVM_ProcFds.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/ProcHost.olean" -c "$B/c/LuaVM_ProcHost.c" "src/LuaVM/ProcHost.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_ProcHost.c" -o "$B/o/LuaVM_ProcHost.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/StrPattern.olean" -c "$B/c/LuaVM_StrPattern.c" "src/LuaVM/StrPattern.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_StrPattern.c" -o "$B/o/LuaVM_StrPattern.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/StrMatch.olean" -c "$B/c/LuaVM_StrMatch.c" "src/LuaVM/StrMatch.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_StrMatch.c" -o "$B/o/LuaVM_StrMatch.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/StrFloatFmt.olean" -c "$B/c/LuaVM_StrFloatFmt.c" "src/LuaVM/StrFloatFmt.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_StrFloatFmt.c" -o "$B/o/LuaVM_StrFloatFmt.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/StrFormat.olean" -c "$B/c/LuaVM_StrFormat.c" "src/LuaVM/StrFormat.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_StrFormat.c" -o "$B/o/LuaVM_StrFormat.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/StrPack.olean" -c "$B/c/LuaVM_StrPack.c" "src/LuaVM/StrPack.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_StrPack.c" -o "$B/o/LuaVM_StrPack.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/Dump.olean" -c "$B/c/LuaVM_Dump.c" "src/LuaVM/Dump.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_Dump.c" -o "$B/o/LuaVM_Dump.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/Utf8Lib.olean" -c "$B/c/LuaVM_Utf8Lib.c" "src/LuaVM/Utf8Lib.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_Utf8Lib.c" -o "$B/o/LuaVM_Utf8Lib.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/StringLib.olean" -c "$B/c/LuaVM_StringLib.c" "src/LuaVM/StringLib.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_StringLib.c" -o "$B/o/LuaVM_StringLib.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/FileRead.olean" -c "$B/c/LuaVM_FileRead.c" "src/LuaVM/FileRead.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_FileRead.c" -o "$B/o/LuaVM_FileRead.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/Eval.olean" -c "$B/c/LuaVM_Eval.c" "src/LuaVM/Eval.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_Eval.c" -o "$B/o/LuaVM_Eval.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/MathTableRandom.olean" -c "$B/c/LuaVM_MathTableRandom.c" "src/LuaVM/MathTableRandom.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_MathTableRandom.c" -o "$B/o/LuaVM_MathTableRandom.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/GcMark.olean" -c "$B/c/LuaVM_GcMark.c" "src/LuaVM/GcMark.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_GcMark.c" -o "$B/o/LuaVM_GcMark.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/Gc.olean" -c "$B/c/LuaVM_Gc.c" "src/LuaVM/Gc.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_Gc.c" -o "$B/o/LuaVM_Gc.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/ProcLib.olean" -c "$B/c/LuaVM_ProcLib.c" "src/LuaVM/ProcLib.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_ProcLib.c" -o "$B/o/LuaVM_ProcLib.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/BasePrims.olean" -c "$B/c/LuaVM_BasePrims.c" "src/LuaVM/BasePrims.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_BasePrims.c" -o "$B/o/LuaVM_BasePrims.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/MathTableSequence.olean" -c "$B/c/LuaVM_MathTableSequence.c" "src/LuaVM/MathTableSequence.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_MathTableSequence.c" -o "$B/o/LuaVM_MathTableSequence.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/FileLib.olean" -c "$B/c/LuaVM_FileLib.c" "src/LuaVM/FileLib.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_FileLib.c" -o "$B/o/LuaVM_FileLib.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/BaseLib.olean" -c "$B/c/LuaVM_BaseLib.c" "src/LuaVM/BaseLib.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_BaseLib.c" -o "$B/o/LuaVM_BaseLib.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/MathTableNumbers.olean" -c "$B/c/LuaVM_MathTableNumbers.c" "src/LuaVM/MathTableNumbers.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_MathTableNumbers.c" -o "$B/o/LuaVM_MathTableNumbers.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/MathTable.olean" -c "$B/c/LuaVM_MathTable.c" "src/LuaVM/MathTable.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_MathTable.c" -o "$B/o/LuaVM_MathTable.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LuaVM/Main.olean" -c "$B/c/LuaVM_Main.c" "src/LuaVM/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LuaVM_Main.c" -o "$B/o/LuaVM_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/LuaVM_Types.o" \
  "$B/o/LuaVM_Number.o" \
  "$B/o/LuaVM_StrBase.o" \
  "$B/o/LuaVM_ProcCmd.o" \
  "$B/o/LuaVM_Init.o" \
  "$B/o/LuaVM_Chunk.o" \
  "$B/o/LuaVM_ChunkLift.o" \
  "$B/o/LuaVM_ModuleLib.o" \
  "$B/o/LuaVM_Cli.o" \
  "$B/o/LuaVM_Driver.o" \
  "$B/o/LuaVM_BaseCore.o" \
  "$B/o/LuaVM_EvalBase.o" \
  "$B/o/LuaVM_BaseLower.o" \
  "$B/o/LuaVM_BaseCoroutine.o" \
  "$B/o/LuaVM_BaseInspect.o" \
  "$B/o/LuaVM_BaseDebug.o" \
  "$B/o/LuaVM_Trace.o" \
  "$B/o/LuaVM_EvalClose.o" \
  "$B/o/LuaVM_EvalOps.o" \
  "$B/o/LuaVM_EvalExpr.o" \
  "$B/o/LuaVM_EvalStmt.o" \
  "$B/o/LuaVM_Lexer.o" \
  "$B/o/LuaVM_ParseCore.o" \
  "$B/o/LuaVM_ParseExpr.o" \
  "$B/o/LuaVM_ParseStmt.o" \
  "$B/o/LuaVM_Parser.o" \
  "$B/o/LuaVM_FileArgs.o" \
  "$B/o/LuaVM_FileTime.o" \
  "$B/o/LuaVM_MathTableArgs.o" \
  "$B/o/LuaVM_MathTableAccess.o" \
  "$B/o/LuaVM_MathTableSort.o" \
  "$B/o/LuaVM_FileStore.o" \
  "$B/o/LuaVM_DumpBase.o" \
  "$B/o/LuaVM_DumpOps.o" \
  "$B/o/LuaVM_DumpExpr.o" \
  "$B/o/LuaVM_DumpStmt.o" \
  "$B/o/LuaVM_ProcFds.o" \
  "$B/o/LuaVM_ProcHost.o" \
  "$B/o/LuaVM_StrPattern.o" \
  "$B/o/LuaVM_StrMatch.o" \
  "$B/o/LuaVM_StrFloatFmt.o" \
  "$B/o/LuaVM_StrFormat.o" \
  "$B/o/LuaVM_StrPack.o" \
  "$B/o/LuaVM_Dump.o" \
  "$B/o/LuaVM_Utf8Lib.o" \
  "$B/o/LuaVM_StringLib.o" \
  "$B/o/LuaVM_FileRead.o" \
  "$B/o/LuaVM_Eval.o" \
  "$B/o/LuaVM_MathTableRandom.o" \
  "$B/o/LuaVM_GcMark.o" \
  "$B/o/LuaVM_Gc.o" \
  "$B/o/LuaVM_ProcLib.o" \
  "$B/o/LuaVM_BasePrims.o" \
  "$B/o/LuaVM_MathTableSequence.o" \
  "$B/o/LuaVM_FileLib.o" \
  "$B/o/LuaVM_BaseLib.o" \
  "$B/o/LuaVM_MathTableNumbers.o" \
  "$B/o/LuaVM_MathTable.o" \
  "$B/o/LuaVM_Main.o" \
  "$B/o/Main.o" \
  -L"$SDK/lib" -L"$TC/lib/lean" -L"$TC/lib" \
  -Wl,--start-group \
  -llojita__sdk_Ownership -llojita__sdk_LojitaRuntime -llojita__sdk_LojitaCtx -lposix_host \
  -lStd -lInit -lleanrt -lcadical \
  -lc++ -lc++abi -lunwind -lgmp -luv \
  -lpthread -ldl -lrt -lm -lc \
  -Wl,--end-group -Wl,--gc-sections \
  -o ./executable
rm -rf "$B"
