import Kernel.Proofs.VisitDescriptorPipe2Journal
import Kernel.Proofs.RunGuardPhysicalReleaseSweep
import Kernel.Proofs.AssemblySeekReplay
import Kernel.Proofs.FsSyscallPipe2Head

namespace Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Pipe2
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.LoaderBoundary (Avoids)
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close.Reap (ReleaseP ReleaseAll)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

abbrev ACert := Kernel.Proofs.Registry.PC.Avoid.OtherCert ReleaseAll

theorem avoid_pipeRow {q : Nat} {U : Fin 4 → Prop} {a : Addr} {n : Nat} {v : BitVec n}
    (hq : q < 16)
    (lo : 0x212960 + 0x1018*q ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x212960 + 0x1018*q + 20)
    (out : ∀ r : Fin 4, r.val = q → ¬ U r) :
    Avoids (ReleaseP U) (Write.store a v).journal := by
  apply widenStore (FsRun.Pipe2.avoid_pipeRow hq lo hi out) (by omega)
  intro p hp hit
  have := hit.bounds
  unfold Window at hp
  omega

theorem avoid_fileArea {a : Addr} {n : Nat} {v : BitVec n}
    (lo : 0x211d60 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x212960) :
    Avoids ReleaseAll (Write.store a v).journal := by
  apply widenStore (FsRecovery.Close.avoid_fileArea lo hi) (by omega)
  intro p hp hit
  have := hit.bounds
  unfold Window at hp
  omega

open Lean Meta Elab Command Term

private def pipeNs := `Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
private def dstNs := `Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Pipe2
private def closeNs := `Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
private def journalNs := `Kernel.Proofs.Registry.PC.Journal
private def descJournalNs := `Kernel.Proofs.Registry.PC.DescJournal

private def target (env : Environment) (n : Name) : Option Name := Id.run do
  if n == ``FsRecovery.Close.avoid_fileArea then return some (dstNs ++ `avoid_fileArea)
  let cands : List Name :=
    if journalNs.isPrefixOf n then [n.replacePrefix journalNs descJournalNs]
    else if closeNs.isPrefixOf n && !(closeNs ++ `Reap).isPrefixOf n then
      [n.replacePrefix closeNs (closeNs ++ `Reap)]
    else if pipeNs.isPrefixOf n then [n.replacePrefix pipeNs dstNs]
    else []
  for c in cands do
    if env.contains c then return some c
  return none

private def rewrite (env : Environment) (e : Expr) : Expr :=
  let test := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.false)
  let sites := e.replace fun t =>
    if t.isAppOfArity ``Kernel.Proofs.Registry.PC.Mx.mark 5 then
      some (mkApp (mkAppN (mkConst ``Kernel.Proofs.Registry.PC.Avoid.markOther) t.getAppArgs) test)
    else if t.isAppOfArity ``Kernel.Proofs.Registry.PC.Site 1 &&
        t.appArg!.isConstOf ``Kernel.Proofs.Registry.PC.Mx.Fixed then
      some (mkConst ``Kernel.Proofs.Registry.PC.Avoid.OtherSite)
    else none
  sites.replace fun t =>
    match t with
    | .const n us =>
      if n == ``Kernel.Proofs.Registry.PC.Avoid.Cert then
        some (mkConst ``Kernel.Proofs.Registry.PC.Avoid.OtherCert)
      else (target env n).map fun m => .const m us
    | _ => none

private def fixHigh (value : Expr) : TermElabM Expr := do
  if !value.getUsedConstants.contains ``SysSeek.Body.avoid_high then return value
  Meta.transform value (pre := fun e => do
    unless e.isAppOfArity ``SysSeek.Body.avoid_high 6 do return .continue
    let args := e.getAppArgs
    let partialProof := mkAppN (mkConst ``SysSeek.Replay.avoid_high) (args.extract 0 5)
    let ty ← whnf (← inferType partialProof)
    let .forallE _ goal _ _ := ty | throwError "Unexpected stack bound at {e}"
    let proof := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
    unless ← isDefEq goal (← inferType proof) do
      throwError "The stack store at {e} fails the tighter bound"
    return .done (mkApp partialProof proof))

private partial def replay (seen : IO.Ref NameSet) (n : Name) : TermElabM Unit := do
  unless pipeNs.isPrefixOf n do return
  if (← seen.get).contains n then return
  seen.modify (·.insert n)
  let env ← getEnv
  let dst := n.replacePrefix pipeNs dstNs
  if env.contains dst then return
  let some info := env.find? n | return
  for d in info.type.getUsedConstants do replay seen d
  let type := rewrite (← getEnv) info.type
  if let .thmInfo _ := info then
    if type == info.type then return
  let value? : Option Expr := match info with
    | .thmInfo d => some d.value
    | .defnInfo d => some d.value
    | _ => none
  if let some v := value? then
    for d in v.getUsedConstants do replay seen d
  let env ← getEnv
  match info with
  | .thmInfo d =>
    let value := rewrite env (← fixHigh d.value)
    try
      addDecl (.thmDecl { name := dst, type, value, levelParams := d.levelParams })
    catch ex =>
      throwError "Rechecking {n} failed\n{ex.toMessageData}"
  | .defnInfo d =>
    let value := rewrite env d.value
    if type == d.type && value == d.value then return
    throwError "Definition {n} needs a widened counterpart in {dstNs}"
  | _ =>
    if type == info.type then return
    throwError "Declaration {n} needs a widened counterpart in {dstNs}"

elab "pipe2_replay " ids:ident+ : command => liftTermElabM do
  let seen ← IO.mkRef ({} : NameSet)
  for id in ids do
    replay seen (pipeNs ++ id.getId)
    unless (← getEnv).contains (dstNs ++ id.getId) do
      throwError "Expected a release certificate at {pipeNs ++ id.getId}"

pipe2_replay frontA flagsBad scansA callA installsA

end Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Pipe2
