import LojitaCtx.Posix.Types
import LojitaCtx.Oracle.WireFunctor
import Ownership.Spec
import LojitaSys.Closure.Sha256
import LojitaSys.Closure.Spec

namespace LojitaSys.Closure.CodecImpl
open LojitaCtx.Posix LojitaCtx.Oracle Ownership.Spec LojitaSys.Closure.Spec

/-- ASCII magic header `"LOJITA_CLOSURE_V1"` for versioned `closure.manifest` framing. -/
def closureMagicV1 : Bytes :=
  [76, 79, 74, 73, 84, 65, 95, 67, 76, 79, 83, 85, 82, 69, 95, 86, 49]

/-- ASCII magic header `"LOJITA_ROLE_V1"` for versioned `role.manifest` framing. -/
def roleMagicV1 : Bytes :=
  [76, 79, 74, 73, 84, 65, 95, 82, 79, 76, 69, 95, 86, 49]

private def natToAsciiBytesGo (n : Nat) (acc : Bytes) : Bytes :=
  let d := UInt8.ofNat (48 + n % 10)
  if h : n < 10 then d :: acc
  else natToAsciiBytesGo (n / 10) (d :: acc)
termination_by n
decreasing_by
  simp_wf; omega

/-- Render a natural number as ASCII decimal bytes (zero `fuel`). -/
def natToAsciiBytes (n : Nat) : Bytes :=
  natToAsciiBytesGo n []

private def joinComma : List Bytes → Bytes
  | [] => []
  | [x] => x
  | x :: xs => x ++ [44] ++ joinComma xs

private def ascii (s : String) : Bytes :=
  s.toUTF8.data.toList

private def packBytesList (xs : List Bytes) : Bytes :=
  packList packChunk xs

private def unpackBytesList (bs : Bytes) : Option (List Bytes × Bytes) :=
  unpackList unpackLastChunk bs

private theorem packChunk_length_u32 {x : Bytes} (h : U32Small (x.length + 4)) :
    U32Small (packChunk x).length := by
  dsimp only [packChunk, u32be]
  simp only [List.length_append, List.length_cons, List.length_nil]
  exact U32Small.mono (by omega) h

private theorem unpackBytesList_packBytesList (xs : List Bytes)
    (hLen : U32Small xs.length)
    (hElem : ∀ x ∈ xs, U32Small (x.length + 4)) (rest : Bytes) :
    unpackBytesList (packBytesList xs ++ rest) = some (xs, rest) :=
  unpackList_packList packChunk unpackLastChunk xs hLen
    (fun x hx => packChunk_length_u32 (hElem x hx))
    (fun x hx => unpackLastChunk_packChunk x (U32Small.mono (by omega) (hElem x hx)))
    rest

private theorem closureMagicV1_u32 : U32Small closureMagicV1.length := by
  simp only [U32Small, closureMagicV1, List.length_cons, List.length_nil]
  omega

private theorem roleMagicV1_u32 : U32Small roleMagicV1.length := by
  simp only [U32Small, roleMagicV1, List.length_cons, List.length_nil]
  omega

/-- Deterministic length-prefixed binary encoder for `ClosureManifest`. -/
def encodeClosureManifest (c : ClosureManifest) : Bytes :=
  packChunk closureMagicV1 ++
  (packChunk c.drvKey ++
  (packChunk c.profileName ++
  (packChunk c.rootRole ++
  (packChunk c.defaultLeafRole ++
  (packBytesList c.roleIds ++
  u32be c.maxConcurrency)))))

/-- Deterministic total decoder for `ClosureManifest`. -/
def decodeClosureManifest (bs : Bytes) : Option ClosureManifest :=
  match unpackChunk bs with
  | some (magic, r0) =>
    if magic == closureMagicV1 then
      match unpackChunk r0 with
      | some (dk, r1) =>
        match unpackChunk r1 with
        | some (pn, r2) =>
          match unpackChunk r2 with
          | some (rr, r3) =>
            match unpackChunk r3 with
            | some (dlr, r4) =>
              match unpackBytesList r4 with
              | some (rids, r5) =>
                match readU32be r5 with
                | some (mc, []) =>
                  some {
                    drvKey          := dk
                    profileName     := pn
                    rootRole        := rr
                    defaultLeafRole := dlr
                    roleIds         := rids
                    maxConcurrency  := mc
                  }
                | _ => none
              | none => none
            | none => none
          | none => none
        | none => none
      | none => none
    else none
  | none => none

/-- Faithful round-trip theorem for `ClosureManifest` serialization. -/
theorem decodeClosureManifest_encodeClosureManifest (c : ClosureManifest) (h : c.Valid) :
    decodeClosureManifest (encodeClosureManifest c) = some c := by
  rcases c with ⟨dk, pn, rr, dlr, rids, mc⟩
  rcases h with ⟨hDk, hPn, hRr, hDlr, hRidsLen, hRidsElem, hMc⟩
  dsimp only [encodeClosureManifest, decodeClosureManifest]
  rw [unpackChunk_packChunk closureMagicV1 closureMagicV1_u32]
  dsimp only
  simp only [beq_self_eq_true, ↓reduceIte]
  rw [unpackChunk_packChunk dk hDk]
  dsimp only
  rw [unpackChunk_packChunk pn hPn]
  dsimp only
  rw [unpackChunk_packChunk rr hRr]
  dsimp only
  rw [unpackChunk_packChunk dlr hDlr]
  dsimp only
  rw [unpackBytesList_packBytesList rids hRidsLen hRidsElem]
  dsimp only
  have hMc0 := readU32be_u32be mc hMc []
  rw [List.append_nil] at hMc0
  rw [hMc0]

/-- Deterministic length-prefixed binary encoder for `RoleManifest`. -/
def encodeRoleManifest (r : RoleManifest) : Bytes :=
  packChunk roleMagicV1 ++
  (packChunk r.roleId ++
  (packBytesList r.allowedChildRoles ++
  (packBytesList r.allowedScopeKinds ++
  (packChunk r.mathSysId ++
  (packChunk r.mathSysMod ++
  (packChunk r.mathSysDecl ++
  (packBytesList r.worldPreludeFiles ++
  (packBytesList r.allowedObjImports ++
  (packChunk r.defaultBackend ++
  (u32be r.defaultTimeoutMs ++
  packBool r.enableEvalFast))))))))))

/-- Deterministic total decoder for `RoleManifest`. -/
def decodeRoleManifest (bs : Bytes) : Option RoleManifest :=
  match unpackChunk bs with
  | some (magic, r0) =>
    if magic == roleMagicV1 then
      match unpackChunk r0 with
      | some (rid, r1) =>
        match unpackBytesList r1 with
        | some (children, r2) =>
          match unpackBytesList r2 with
          | some (scopes, r3) =>
            match unpackChunk r3 with
            | some (msId, r4) =>
              match unpackChunk r4 with
              | some (msMod, r5) =>
                match unpackChunk r5 with
                | some (msDecl, r6) =>
                  match unpackBytesList r6 with
                  | some (preludes, r7) =>
                    match unpackBytesList r7 with
                    | some (imports, r8) =>
                      match unpackChunk r8 with
                      | some (backend, r9) =>
                        match readU32be r9 with
                        | some (timeoutMs, r10) =>
                          match unpackBool r10 with
                          | some (evalFast, []) =>
                            some {
                              roleId            := rid
                              allowedChildRoles := children
                              allowedScopeKinds := scopes
                              mathSysId         := msId
                              mathSysMod        := msMod
                              mathSysDecl       := msDecl
                              worldPreludeFiles := preludes
                              allowedObjImports := imports
                              defaultBackend    := backend
                              defaultTimeoutMs  := timeoutMs
                              enableEvalFast    := evalFast
                            }
                          | _ => none
                        | none => none
                      | none => none
                    | none => none
                  | none => none
                | none => none
              | none => none
            | none => none
          | none => none
        | none => none
      | none => none
    else none
  | none => none

/-- Faithful round-trip theorem for `RoleManifest` serialization. -/
theorem decodeRoleManifest_encodeRoleManifest (r : RoleManifest) (h : r.Valid) :
    decodeRoleManifest (encodeRoleManifest r) = some r := by
  rcases r with ⟨rid, ch, sc, mId, mMod, mDecl, prel, imps, bk, toMs, evF⟩
  rcases h with ⟨hRid, hChL, hChE, hScL, hScE, hMId, hMMod, hMDecl, hPrL, hPrE, hImL, hImE, hBk, hTo⟩
  dsimp only [encodeRoleManifest, decodeRoleManifest]
  rw [unpackChunk_packChunk roleMagicV1 roleMagicV1_u32]
  dsimp only
  simp only [beq_self_eq_true, ↓reduceIte]
  rw [unpackChunk_packChunk rid hRid]
  dsimp only
  rw [unpackBytesList_packBytesList ch hChL hChE]
  dsimp only
  rw [unpackBytesList_packBytesList sc hScL hScE]
  dsimp only
  rw [unpackChunk_packChunk mId hMId]
  dsimp only
  rw [unpackChunk_packChunk mMod hMMod]
  dsimp only
  rw [unpackChunk_packChunk mDecl hMDecl]
  dsimp only
  rw [unpackBytesList_packBytesList prel hPrL hPrE]
  dsimp only
  rw [unpackBytesList_packBytesList imps hImL hImE]
  dsimp only
  rw [unpackChunk_packChunk bk hBk]
  dsimp only
  rw [readU32be_u32be toMs hTo]
  dsimp only
  have hEv0 := unpackBool_packBool evF []
  rw [List.append_nil] at hEv0
  rw [hEv0]

/-- Encode a single `Ownership.Spec.ActivationPolicy` into `activation.conf` syntax. -/
def encodeActivationPolicy : ActivationPolicy → Bytes
  | .alwaysOn             => [97, 108, 119, 97, 121, 115, 79, 110]
  | .lazySocket none      => [108, 97, 122, 121]
  | .lazySocket (some ms) => [108, 97, 122, 121, 58] ++ natToAsciiBytes ms

/-- Deterministically encode `activation.conf` matching `Ownership.PosixFunctor.parseActivationConfig`. -/
def encodeActivationConf (entries : ActivationConfTable) : Bytes :=
  entries.foldl (fun acc (srvId, pol) =>
    acc ++ srvId ++ [61] ++ encodeActivationPolicy pol ++ [10]) []

/-- Human-readable KV summary of a `ClosureManifest` (for `lojita-assembler inspect-closure`). -/
def formatClosureManifestKv (c : ClosureManifest) : Bytes :=
  ascii "drvKey=" ++ c.drvKey ++ [10] ++
  ascii "profileName=" ++ c.profileName ++ [10] ++
  ascii "rootRole=" ++ c.rootRole ++ [10] ++
  ascii "defaultLeafRole=" ++ c.defaultLeafRole ++ [10] ++
  ascii "roles=" ++ joinComma c.roleIds ++ [10] ++
  ascii "maxConcurrency=" ++ natToAsciiBytes c.maxConcurrency ++ [10]

/-- Human-readable KV summary of a `RoleManifest` (for `lojita-assembler inspect-closure`). -/
def formatRoleManifestKv (r : RoleManifest) : Bytes :=
  ascii "roleId=" ++ r.roleId ++ [10] ++
  ascii "allowedChildRoles=" ++ joinComma r.allowedChildRoles ++ [10] ++
  ascii "allowedScopeKinds=" ++ joinComma r.allowedScopeKinds ++ [10] ++
  ascii "mathSysId=" ++ r.mathSysId ++ [10] ++
  ascii "mathSysMod=" ++ r.mathSysMod ++ [10] ++
  ascii "mathSysDecl=" ++ r.mathSysDecl ++ [10] ++
  ascii "worldPreludeFiles=" ++ joinComma r.worldPreludeFiles ++ [10] ++
  ascii "allowedObjImports=" ++ joinComma r.allowedObjImports ++ [10] ++
  ascii "defaultBackend=" ++ r.defaultBackend ++ [10] ++
  ascii "defaultTimeoutMs=" ++ natToAsciiBytes r.defaultTimeoutMs ++ [10] ++
  ascii "enableEvalFast=" ++ ascii (if r.enableEvalFast then "true" else "false") ++ [10]

theorem encodeActivationPolicy_laws :
    encodeActivationPolicy .alwaysOn = [97, 108, 119, 97, 121, 115, 79, 110] ∧
    encodeActivationPolicy (.lazySocket none) = [108, 97, 122, 121] ∧
    encodeActivationPolicy (.lazySocket (some 200)) = [108, 97, 122, 121, 58, 50, 48, 48] := by
  refine ⟨rfl, rfl, ?_⟩
  simp only [encodeActivationPolicy, natToAsciiBytes]
  rw [natToAsciiBytesGo, natToAsciiBytesGo, natToAsciiBytesGo]
  rfl

end LojitaSys.Closure.CodecImpl
