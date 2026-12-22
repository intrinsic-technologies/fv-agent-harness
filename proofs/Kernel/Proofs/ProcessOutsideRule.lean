import Kernel.Proofs.AssemblyDriverFramedOrigin
import Kernel.Proofs.ProcessFilesRouted

namespace Kernel.Proofs.Direct.ProcessOutside.Save
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.Schedule
open Direct.LoaderBoundary (AvoidCert Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

def Protected (p : Addr) : Prop :=
  SlotModel.SysTransition.Driver.Framed.Protected p ∨ FsRun.Metadata p

theorem protect {a : Addr} {n : Nat} {v : BitVec n}
    (ok : Avoids SlotModel.SysTransition.Driver.Framed.Protected (Write.store a v).journal)
    (upper : a.toNat + n/8 ≤ 2^64)
    (apart : (0x20d008 ≤ a.toNat ∧ a.toNat + n/8 ≤ 0x222ae0) ∨ 0x629300 ≤ a.toNat) :
    Avoids Protected (Write.store a v).journal := by
  refine ⟨ok.1,?_⟩
  rintro p b mem (old|fresh)
  · exact ok.2 p b mem old
  obtain ⟨j,hj,rfl,_⟩ := (BusMemory.entry_iff a p v b).mp mem
  unfold FsRun.Metadata Window at fresh
  rw [addr_sum _ _ (by omega)] at fresh
  omega

namespace LoaderBoundary

theorem protectedConst {a : Addr} {n : Nat} {v : BitVec n}
    (mac : Separate a (n/8) 0x62a9c6 6) (flag : Separate a (n/8) 0x62a9d8 4)
    (check : decide (0x222ae0 ≤ a.toNat ∧ a.toNat + n/8 ≤ 0x1a00000) = true)
    (bound : decide (a.toNat + n/8 ≤ 0x1604000 ∧
      (a.toNat + n/8 ≤ 0x62a988 ∨ 0x62aa00 ≤ a.toNat)) = true)
    (clock : decide (a.toNat + n/8 ≤ 0x629968 ∨ 0x629978 ≤ a.toNat) = true)
    (high : decide (0x629300 ≤ a.toNat) = true) :
    Avoids Protected (Write.store a v).journal := by
  have := of_decide_eq_true check
  exact protect (SlotModel.SysTransition.Driver.Framed.LoaderBoundary.protectedConst mac flag check bound clock)
    (by omega) (.inr (of_decide_eq_true high))

theorem protectedSavedRsp (v : Addr) : Avoids Protected (Write.store 0x62a980 v).journal :=
  protect (SlotModel.SysTransition.Driver.Framed.LoaderBoundary.protectedSavedRsp v) (by decide) (by decide)

theorem protectedFrameWord {k : Nat} (i : Fin 16) (hk : k < 22) (v : Addr) :
    Avoids Protected (Write.store (cell (procTF i) k) v).journal := by
  have base := procTF_nat i
  have low : (cell (procTF i) k).toNat = (procTF i).toNat + 8*k :=
    addr_sum _ _ (by omega)
  exact protect (SlotModel.SysTransition.Driver.Framed.LoaderBoundary.protectedFrameWord i hk v) (by omega) (by omega)

end LoaderBoundary

abbrev Safe.Proof := AvoidCert Protected NetRun.Pid.Checked

open Lean Elab Command
private def original := `Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed
private def target := `Kernel.Proofs.Direct.ProcessOutside.Save

private def strengthen (env : Environment) (owner out : Name) (e : Expr) : Expr :=
  let stores := e.replace fun t =>
    if t.isAppOfArity ``SlotModel.SysTransition.Driver.Framed.LoaderBoundary.protectedConst 8 then
      let yes := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
      some (mkApp (mkAppN (mkConst ``LoaderBoundary.protectedConst) t.getAppArgs) yes)
    else none
  stores.replace fun t =>
    match t with
    | .const n us =>
      if owner.isPrefixOf n && env.contains (n.replacePrefix owner out) then
        some (.const (n.replacePrefix owner out) us)
      else if original.isPrefixOf n && env.contains (n.replacePrefix original target) then
        some (.const (n.replacePrefix original target) us)
      else none
    | _ => none

private def replayAt (owner out id : Name) : CommandElabM Unit := do
  let env ← getEnv
  let src := owner ++ id
  let name := out ++ id
  let some (.thmInfo d) := env.find? src | throwError "Expected a theorem at {src}"
  let type := strengthen env owner out d.type
  let value := strengthen env owner out d.value
  liftCoreM (addDecl (.thmDecl { name, type, value, levelParams := d.levelParams }))

elab "outside_driver " id:ident : command =>
  replayAt original target id.getId

elab "outside_driver_in " src:ident dst:ident id:ident : command =>
  replayAt src.getId dst.getId id.getId

end Kernel.Proofs.Direct.ProcessOutside.Save
