import Kernel.Proofs.FlowCertTransportEarlyHighChecks

namespace Kernel.Proofs.Direct.NetRun.Early.High.Guard
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.Direct.UserCopy Kernel.Proofs.Direct.UserCopy.Bulk
open SlotModel.SysTransition (RxOut)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 600000

variable {m : Ram} {i : Fin 16} {va len s ret : Addr} {x : View}
  {w : InitialWorld} {D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem enterCopy (h : Caller true s ret x) (lo : 0x1220010 ≤ s.toNat)
    (safe : RxOut x.regs[2]) : Guard w D J 13 x (UserCopy.Bulk.Entry true s x) := by
  have sp : x.regs[4] = s+24+48 := by simpa [BitVec.add_assoc] using h.sp
  have bound := h.stack.1
  have nat : (s+24).toNat = s.toNat+24 := addr_sum s 24 (by omega)
  exact (saveCopy h.pc sp h.upper (by omega) safe).bind fun _ p =>
    ofGuard (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.Boot.Bulk.header
      (wr := true) (s := s) (x := x) p)

theorem preflight (m : Ram) (i : Fin 16) (ne : len ≠ 0)
    (fit : va.toNat + len.toNat < 2^64) :
    ∃ n, ∀ {w D J s ret x}, Request m true i va len s ret x → RxOut x.regs[2] →
      Guard w D J n x (Preflight true s ret (UserCopy.Leaf.result m true i va (va+len)) x) := by
  obtain ⟨n,check⟩ := Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.Boot.Leaf.check_leaves m true i (Access.nonempty ne fit)
  refine ⟨13 + (4 + (10 + (n + 3))),?_⟩
  intro w D J s ret x h safe
  refine (enterCopy h.toCaller h.lo safe).bind ?_
  intro y e
  refine (ofGuard (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.Boot.Bulk.add h.stack e (by rw [h.size]; exact ne) h.lo)).bind ?_
  intro z a
  have lo : 0x62a9dc ≤ (s-8).toNat := by have := h.lower.2; have := h.lo; omega
  refine (ofGuard (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.Boot.Bulk.checkCall a h.procArg (by rw [h.start,h.size]; exact fit) h.callArea lo)).bind ?_
  intro u c
  refine (ofGuard (check (h.leaf c))).bind ?_
  intro t r
  exact (ofGuard (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.Boot.Bulk.checkResult c r)).weaken fun _ q => q.returned h c r

theorem accepted (ne : len ≠ 0) (good : Access.result m true i va len = 0) :
    va.toNat + len.toNat < 2^64 ∧ UserCopy.Leaf.Allowed m true i va (va+len) ∧
      ∃ n, ∀ {w D J s ret x}, Request m true i va len s ret x → RxOut x.regs[2] →
        Guard w D J n x (UserCopy.Bulk.Ready true i s ret x) := by
  by_cases wrap : 2^64 ≤ va.toNat + len.toNat
  · rw [Access.result,ite_eq_right ne,ite_eq_left wrap] at good
    exact ((show UserCopy.Leaf.fault ≠ 0 by decide) good).elim
  rw [Access.result,ite_eq_right ne,ite_eq_right wrap] at good
  have fit := Nat.lt_of_not_ge wrap
  obtain ⟨n,run⟩ := preflight m i ne fit
  refine ⟨fit,?_,n+8,?_⟩
  · apply Classical.byContradiction; intro bad
    rw [UserCopy.Leaf.result_eq m true i (Access.nonempty ne fit),ite_eq_right bad] at good
    exact (show UserCopy.Leaf.fault ≠ 0 by decide) good
  intro w D J s ret x h safe
  refine (run h safe).bind ?_
  intro y p
  rw [good] at p
  exact ofGuard (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.Boot.Bulk.start h p)

end Kernel.Proofs.Direct.NetRun.Early.High.Guard
