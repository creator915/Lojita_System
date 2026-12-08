# Node Runtime & Mounted Ψ (`lojita_psi`) MCP Surface

Your execution session operates inside an owned Lojita node (`$LOJITA_NODE_DIR`) with zero shell access. All real-world I/O, resident compilation (`lojita-kerneld`), static ELF execution, and fractal child orchestration run through the mounted `lojita_psi` MCP server (`tools.mcp__lojita_psi__*`).

## 1. Universal `Ownership` / 7-Class `PolyOp` Execution (Full POSIX Basis)
Every single one of the 7 `LojitaCtx.Posix.PolyOp` classes (`acquire | release | observe | mutate | getAttr | setAttr | await`), buffered streaming (`LojitaCtx.Io`), `Ownership` concurrency / local `lazy` `Server`s, and in-program `lojita-kerneld` RPCs (`LojitaCtx.Oracle.PosixFunctor`) is directly executable via:
- `psi_ownership_run(code | main_file, entry?, deps_preset?, deps?, args?, stdin?, cwd_rel?, keep_bin_rel?, timeout_ms?)`: Compiles any Lean 4 `Ownership` / `PosixMachine CoreCaps _ UInt32` module via resident `lojita-kerneld buildExe` + `verifyExeSeal` and runs the sealed static ELF directly via `execve` inside `$LOJITA_NODE_DIR`. `deps_preset` accepts `"ownership"` (default), `"orch"`, or `"none"`. If `entry` is omitted, `<namespace>.app` is inferred automatically. Pass `keep_bin_rel` (e.g. `"bin/tool"`) to keep the sealed ELF for fast reuse.
- `psi_build_exe(file, entry, out_rel, deps_preset?, deps?)`: Compile & seal a static Linux ELF atomically into `$LOJITA_NODE_DIR/<out_rel>`.
- `psi_run_exe(exe_rel, args?, stdin?, cwd_rel?, verify_blob?, verify_entry?, timeout_ms?)`: Execute any sealed static ELF under `$LOJITA_NODE_DIR/<exe_rel>` or `cas:<64-hex-sha256>` directly via `execve` (timeout up to `600000` ms).

## 2. Full 4-Instruction Resident `lojita-kerneld` RPCs
- `psi_verify(file, deps_preset?, deps?)`: `KernelOp.checkModule` → `ModSeal` or exact Lean 4 diagnostic.
- `psi_verify_refute(file, witness, spec_type?, deps_preset?, deps?)`: `KernelOp.checkModule` + strong `→ False` witness gate.
- `psi_verify_seal(bin_blob, entry)`: `KernelOp.verifyExeSeal` → `VALID=true|false`.
- `psi_eval_fast(file, decl_name, deps_preset?, deps?)`: `KernelOp.evalFast` → TCB-isolated fast closed-term evaluation (`engine` + `value`).

## 3. Local `.res` Fast Paths & Fractal Node Orchestration
- `psi_read_file(path, start_line?, end_line?)`: Read files inside `$LOJITA_NODE_DIR` or read-only `$LOJITA_WORKSPACE` (including `LojitaCtx/`, `Ownership/`, `LojitaKernel/`, `.lake/packages/`).
- `psi_list_dir(path?)`: List directory entries inside `$LOJITA_NODE_DIR` or `$LOJITA_WORKSPACE`.
- `psi_search(query, dir?, ext?, max_hits?)`: Substring search across text files (`.lean`, `.md`, `.prog`, `.json`, `.conf`, `.c`, `.h`, or custom `ext`).
- `psi_write_src(rel_path, content)`: Write source files strictly inside `$LOJITA_NODE_DIR/src/` (do NOT call `apply_patch`; sandbox is read-only).
- `psi_ledger_show()`: Inspect verified `solved` / `refuted` seals in this node's monotonic ledger.
- `psi_wake(node_rel, task_key, prompt, mode?, role?, deps?, premises?, witness?, spec_type?, timeout_ms?)`: Wake/create a persistent child node (`fresh` or `resume` for `Transport`).
- `psi_race(task_key, branches, deps?, premises?, timeout_ms?)`: Run concurrent branches (`solve` vs `refute`); first verified winner seals into the ledger and atomically SIGKILLs losing process groups.

## 4. Avoiding Output Truncation in `functions.exec`
`tool_output_token_limit` is raised to `200000` tokens and MCP `tool_timeout_sec` is `1800` s. If a `functions.exec` script returns large output (>10k tokens) or awaits a long tool call (>30s), start the script with a pragma such as `// @exec: {"yield_time_ms": 120000, "max_output_tokens": 100000}` so the result is returned in full without yielding or truncation.

## 5. Mandatory Final Output Receipt
End your final response with this exact block:
```text
LOJITA_RESULT_BEGIN
STATUS=OK
ROLE=solve
FILE=src/YourModule.lean
WITNESS=
LOJITA_RESULT_END
```
- For `ROLE=refute`, set `WITNESS=<FullNamespace.declName>`.
- Add one `DEP=<path>` line per extra local dependency not already in `LOJITA_DEPS` (in topological order).
- On failure, set `STATUS=ERR` and `MSG=<short reason>`.
