import Kernel.Proofs.AssemblyLeafRule
import Kernel.Proofs.RunGuardExitTyped
import Kernel.Proofs.RunGuardAnswerOrphanReturn

namespace Kernel.Proofs.Registry.PC.ReapJournal
open Direct Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Direct.LoaderBoundary (Avoids)
open Direct.ProcessRun (fieldAddr field_nat)
open Kernel.Proofs.KernelObjects.Proc (inodeRefs inodeRefs_toNat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

abbrev kept := Widen Journal.kept
abbrev Cert := Avoid.OtherCert kept

theorem above {a : Addr} {n : Nat} {v : BitVec n}
    (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x1240000) :
    Avoids kept (Write.store a v).journal := PhysicalJournal.above lo hi

leaf_replay Kernel.Proofs.Registry.PC.Journal keeping Kernel.Proofs.Registry.PC.Journal.kept for
  empty Cert.silent Cert.done Cert.bind Cert.weaken exitAreaWord stackBase roomWord

theorem cwdWord (i : Fin 16) (v : BitVec 32) :
    Avoids kept (Write.store (fieldAddr i 724) v).journal := by
  have := field_nat i (off := 724) (by decide)
  apply widenStore (Journal.cwdWord i v) (by omega)
  intro p hp hit
  unfold Window at hp
  rcases hit with (u | ⟨j,h⟩) | pid | (c | d) | budget | admin
  · unfold Window at u
    omega
  · unfold Window at h
    by_cases eq : i.val = j.val <;> omega
  · unfold Window at pid
    omega
  · unfold Window at c
    omega
  · unfold Window at d
    omega
  · unfold NetRun.BudgetBytes Window at budget
    omega
  · unfold Window at admin
    omega

theorem refsWord {c : BitVec 32} (small : c.toNat < 256) (v : BitVec 32) :
    Avoids kept (Write.store (inodeRefs c) v).journal := by
  have := inodeRefs_toNat small
  apply widenStore (Journal.refsWord small v) (by omega)
  intro p hp hit
  have := hit.bounds
  unfold Window at hp
  omega

theorem inodeStore {a : Addr} {n : Nat} {v : BitVec n}
    (lo : 0x222ae0 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x62a9c6)
    (tight : a.toNat + n/8 ≤ 0x629300) :
    Avoids kept (Write.store a v).journal := by
  apply widenStore (Journal.high lo hi) (by omega)
  intro p hp hit
  have := hit.bounds
  unfold Window at hp
  omega

open Lean Meta Elab Command Term

private def insertBound (value : Expr) : TermElabM Expr := do
  if !value.getUsedConstants.contains ``Journal.high then return value
  Meta.transform value (pre := fun e => do
    unless e.isAppOfArity ``Journal.high 5 do return .continue
    let partialProof := mkAppN (mkConst ``inodeStore) e.getAppArgs
    let .forallE _ goal _ _ ← inferType partialProof | throwError "Missing RAMFS bound"
    let m ← mkFreshExprMVar goal
    let tac ← `(tactic| omega)
    let rest ← withoutErrToSorry <| Tactic.run m.mvarId! (Tactic.evalTactic tac)
    unless rest.isEmpty do throwError "Unresolved store at {e}"
    return .done (mkApp partialProof (← instantiateMVars m)))

private def recheck (env : Environment) (expr : Expr) : Expr :=
  let test := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.false)
  let sites := expr.replace fun t =>
    if t.isAppOfArity ``Mx.mark 5 then
      some (mkApp (mkAppN (mkConst ``Avoid.markOther) t.getAppArgs) test)
    else if t.isAppOfArity ``Site 1 && t.appArg!.isConstOf ``Mx.Fixed then
      some (mkConst ``Avoid.OtherSite)
    else none
  sites.replace fun t =>
    match t with
    | .const n us =>
      if n == ``Avoid.Cert then some (mkConst ``Avoid.OtherCert)
      else
        let dst := n.replacePrefix `Kernel.Proofs.Registry.PC.Journal `Kernel.Proofs.Registry.PC.ReapJournal
        if dst != n && env.contains dst then some (.const dst us) else none
    | _ => none

elab "reap_inode " id:ident : command => liftTermElabM do
  let env ← getEnv
  let src := `Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.FsRecovery ++ id.getId
  let name := `Kernel.Proofs.Registry.PC.ReapJournal.Checked.SlotModel.FsRecovery ++ id.getId
  let some (.thmInfo d) := env.find? src | throwError "Unknown theorem {src}"
  let value ← insertBound d.value
  let decl : TheoremVal := { name, type := recheck env d.type, value := recheck env value, levelParams := d.levelParams }
  addDecl (.thmDecl decl)

reap_inode Close.callInode
reap_inode Inode.erase
reap_inode Inode.header

leaf_journal_in Kernel.Proofs.Registry.PC.ReapJournal SlotModel.ProcessRun.exit_prologue
leaf_journal_in Kernel.Proofs.Registry.PC.ReapJournal SlotModel.ProcessRun.exit_directory
leaf_journal_in Kernel.Proofs.Registry.PC.ReapJournal SlotModel.FsRecovery.Close.putInode
leaf_journal_in Kernel.Proofs.Registry.PC.ReapJournal SlotModel.ProcessRun.exit_restore
leaf_journal_in Kernel.Proofs.Registry.PC.ReapJournal SlotModel.SysTransition.BadStart.reschedule
leaf_journal_in Kernel.Proofs.Registry.PC.ReapJournal SlotModel.FsRecovery.Close.select
leaf_journal_in Kernel.Proofs.Registry.PC.ReapJournal SlotModel.FsRecovery.Close.advance
leaf_journal_in Kernel.Proofs.Registry.PC.ReapJournal SlotModel.FsRecovery.Close.after_call
leaf_journal_in Kernel.Proofs.Registry.PC.ReapJournal SlotModel.FsRecovery.Close.finish
leaf_journal_in Kernel.Proofs.Registry.PC.ReapJournal SlotModel.FsRecovery.Close.prepare
leaf_journal_in Kernel.Proofs.Registry.PC.ReapJournal SlotModel.FsRecovery.Close.shared
leaf_journal_in Kernel.Proofs.Registry.PC.ReapJournal SlotModel.FsRecovery.Close.pop
leaf_journal_in Kernel.Proofs.Registry.PC.ReapJournal SlotModel.FsRecovery.Close.isReader
leaf_journal_in Kernel.Proofs.Registry.PC.ReapJournal SlotModel.FsRecovery.Close.writer
leaf_journal_in Kernel.Proofs.Registry.PC.ReapJournal SlotModel.FsRecovery.Close.pipeIndex
leaf_journal_in Kernel.Proofs.Registry.PC.ReapJournal SlotModel.FsRecovery.Close.remaining
leaf_journal_at Kernel.Proofs.Registry.PC.ReapJournal Kernel.Proofs.Direct.SlotModel.FsRecovery.Close.callPutAll
leaf_journal_at Kernel.Proofs.Registry.PC.ReapJournal Kernel.Proofs.Direct.SlotModel.FsRecovery.Close.enterAll

elab "reap_release " src:ident " for " ids:ident+ : command => do
  let closeNs := `Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
  let exitNs := `Kernel.Proofs.Direct.SlotModel.ProcessRun
  for id in ids do
    let env ← getEnv
    let srcName := src.getId ++ id.getId
    let name := src.getId ++ `Reap ++ id.getId
    let some (.thmInfo d) := env.find? srcName | throwError "Unknown theorem {srcName}"
    let move := fun (e : Expr) => (recheck env e).replace fun t =>
      match t with
      | .const n us =>
        let dst :=
          if n == closeNs ++ `callPutAll || n == closeNs ++ `enterAll then
            n.replacePrefix closeNs `Kernel.Proofs.Registry.PC.ReapJournal
          else if closeNs.isPrefixOf n then n.replacePrefix closeNs (closeNs ++ `Reap)
          else if exitNs.isPrefixOf n then n.replacePrefix exitNs (exitNs ++ `Reap)
          else n
        if dst != n && env.contains dst then some (.const dst us) else none
      | _ => none
    let type := move d.type
    if type == d.type then throwError "Unchanged release certificate {srcName}"
    let decl : TheoremVal := { name, type, value := move d.value, levelParams := d.levelParams }
    liftCoreM (addDecl (.thmDecl decl))

leaf_journal_in Kernel.Proofs.Registry.PC.ReapJournal SlotModel.FsRecovery.Close.find
end Kernel.Proofs.Registry.PC.ReapJournal
