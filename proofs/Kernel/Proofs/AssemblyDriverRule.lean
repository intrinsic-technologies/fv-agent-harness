import Kernel.Proofs.SlotModelHistoryPid
import Kernel.Proofs.NetRunFirst

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.Driver
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.Schedule
open Direct.LoaderBoundary (AvoidCert Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def Miss (p : Addr) : Prop :=
  NetRun.BudgetBytes p ∨ Window 0x62a9e0 2 p ∨
    (enaTxSqBase ≤ p.toNat ∧ p.toNat < enaTxSqBase + enaRingPageSize) ∨
    (enaRxSqBase ≤ p.toNat ∧ p.toNat < enaRxSqBase + enaRingPageSize)

def Protected (p : Addr) : Prop := History.Protected p ∨ Miss p

theorem Miss.bounds {p : Addr} (hp : Miss p) :
    (0x62a988 ≤ p.toNat ∧ p.toNat < 0x62aa00) ∨
    (0x1604000 ≤ p.toNat ∧ p.toNat < 0x1607000) := by
  rcases hp with h | h | h | h
  · change 0x62a988 ≤ p.toNat ∧ p.toNat < 0x62a988 + 16 at h
    omega
  · unfold Window at h
    omega
  · change 0x1604000 ≤ p.toNat ∧ p.toNat < 0x1605000 at h
    omega
  · exact .inr ⟨Nat.le_trans (by decide : 0x1604000 ≤ 0x1606000) h.1,h.2⟩

theorem protectedStore {a : Addr} {n : Nat} {v : BitVec n}
    (ok : Avoids History.Protected (Write.store a v).journal)
    (upper : a.toNat + n/8 ≤ 0x1604000)
    (separate : a.toNat + n/8 ≤ 0x62a988 ∨ 0x62aa00 ≤ a.toNat) :
    Avoids Protected (Write.store a v).journal := by
  refine ⟨ok.1,?_⟩
  rintro p b mem (orig | driver)
  · exact ok.2 p b mem orig
  have bad := driver.bounds
  obtain ⟨j,hj,rfl,_⟩ := (BusMemory.entry_iff a p v b).mp mem
  rw [addr_sum _ _ (by omega)] at bad
  omega

namespace LoaderBoundary

theorem protectedConst {a : Addr} {n : Nat} {v : BitVec n}
    (mac : Separate a (n/8) 0x62a9c6 6) (flag : Separate a (n/8) 0x62a9d8 4)
    (check : decide (0x222ae0 ≤ a.toNat ∧ a.toNat + n/8 ≤ 0x1a00000) = true)
    (bound : decide (a.toNat + n/8 ≤ 0x1604000 ∧
      (a.toNat + n/8 ≤ 0x62a988 ∨ 0x62aa00 ≤ a.toNat)) = true) :
    Avoids Protected (Write.store a v).journal :=
  protectedStore (History.LoaderBoundary.protectedConst mac flag check)
    (of_decide_eq_true bound).1 (of_decide_eq_true bound).2

theorem protectedSavedRsp (v : Addr) : Avoids Protected (Write.store 0x62a980 v).journal :=
  protectedStore (History.LoaderBoundary.protectedSavedRsp v) (by decide) (by decide)

theorem protectedFrameWord {k : Nat} (i : Fin 16) (hk : k < 22) (v : Addr) :
    Avoids Protected (Write.store (cell (procTF i) k) v).journal := by
  have base := procTF_nat i
  have low : (cell (procTF i) k).toNat = (procTF i).toNat + 8*k :=
    addr_sum _ _ (by omega)
  exact protectedStore (History.LoaderBoundary.protectedFrameWord i hk v)
    (by omega) (.inl (by omega))
end LoaderBoundary

namespace Safe

theorem pushLog {i : Fin 16} {x : View} {ret : Addr} (h : Caller i ret x) (v : Addr) :
    Avoids Protected (Write.store (x.regs[4]-8) v).journal := by
  have lo := h.lo
  have hi := h.hi
  exact protectedStore (History.Safe.pushLog h v)
    (by rw [h.sp]; omega) (.inr (by rw [h.sp]; omega))
end Safe

open Lean Elab Command

private def original := `Kernel.Proofs.Direct.SlotModel.SysTransition.History
private def target := `Kernel.Proofs.Direct.SlotModel.SysTransition.Driver

private def replay (env : Environment) (e : Expr) : Expr :=
  let stores := e.replace fun t =>
    if t.isAppOfArity ``History.LoaderBoundary.protectedConst 6 then
      let eq := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
      some (mkApp (mkAppN (mkConst ``LoaderBoundary.protectedConst) t.getAppArgs) eq)
    else none
  stores.replace fun t =>
    match t with
    | .const n us =>
      let dst := n.replacePrefix original target
      if dst != n && env.contains dst then some (.const dst us) else none
    | _ => none

end Kernel.Proofs.Direct.SlotModel.SysTransition.Driver
