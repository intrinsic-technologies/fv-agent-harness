import Kernel.Proofs.ProcessRingsReleaseCode

namespace Kernel.Proofs.Direct.ProcessRings.Release
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Registry.PC
set_option autoImplicit false
set_option maxRecDepth 8192

theorem Code.narrow {P : Addr → Prop} (rows : ∀ p, BootRows p → P p)
    {T : Addr → Prop} {n : Nat} {x : View} {Q : View → Prop} {S : Addr → Form → Prop}
    (h : AvoidCert P S n x Q) (sub : ∀ p, T p → P p) : Code T S n x Q :=
  Code.fixed h sub rows

theorem journalRows (p : Addr) (row : BootRows p) : ReapJournal.kept p := by
  have := row.bounds
  exact .inl (.inr (.inr ⟨by omega,by omega⟩))

open Lean Elab Command

private def strengthen (env : Environment) (src : Name) (e : Expr) : Expr :=
  let closeNs := `Kernel.Proofs.Direct.SlotModel.FsRecovery.Close.Reap
  let codeNs := `Kernel.Proofs.Direct.ProcessRings.Release.Code
  let avoidNs := `Kernel.Proofs.Direct.LoaderBoundary.AvoidCert
  e.replace fun t =>
    if t.isAppOfArity ``AvoidCert.mono 1 then
      let P := t.appArg!
      let proof := if P.isConstOf ``ReapJournal.kept ||
          P.isConstOf `Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Reap.Prologue.kept then
          ``journalRows else closeNs ++ `Live.allRows
      some (mkApp2 (mkConst ``Code.narrow) P (mkConst proof))
    else match t with
    | .const n us =>
      let dst :=
        if n == ``Avoid.OtherCert then ``OtherCode
        else if n == closeNs ++ `ReleaseP.ofJournal then closeNs ++ `Live.ofJournal
        else if avoidNs.isPrefixOf n then n.replacePrefix avoidNs codeNs
        else if closeNs.isPrefixOf n then n.replacePrefix closeNs (closeNs ++ `Live)
        else n.replacePrefix src (src ++ `Live)
      if dst != n && env.contains dst then some (.const dst us) else none
    | _ => none

elab "release_rows " src:ident " for " ids:ident+ : command => do
  let source := src.getId
  for id in ids do
    let env ← getEnv
    let old := source ++ id.getId
    let some (.thmInfo d) := env.find? old | throwError "Missing release proof {old}"
    let name := source ++ `Live ++ id.getId
    let type := strengthen env source d.type
    if type == d.type then throwError "Unchanged release proof {old}"
    let value := strengthen env source d.value
    let decl : TheoremVal := { name, type, value, levelParams := d.levelParams }
    liftCoreM (addDecl (.thmDecl decl))

release_rows Kernel.Proofs.Direct.SlotModel.FsRecovery.Close.Reap for
  putWriterAvoid putReaderAvoid
  resolveReaderAvoid resolveWriterAvoid resolveAvoid
  lastReturnAvoid lastReleaseAvoid ofilePutAvoid
  loopPutAvoid releaseCellAvoid cellAvoid nextCellAvoid sweepAvoid closeTableAvoid

release_rows Kernel.Proofs.Direct.SlotModel.ProcessRun.Reap for
  AtClose.sweepAvoid exitHandlesAvoid exitReleaseAvoid

end Kernel.Proofs.Direct.ProcessRings.Release
