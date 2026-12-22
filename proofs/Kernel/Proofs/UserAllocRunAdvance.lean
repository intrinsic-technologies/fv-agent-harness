import Kernel.Proofs.UserAllocRunIterSites
import Kernel.Proofs.UserAllocRunCursor
import Kernel.Proofs.UserCopyRunSlotBulk
import Kernel.Proofs.PrepParamsBranches

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.UserAlloc (cursor4K cursor2M inc4K inc2M cursor4K_nat cursor2M_nat)
open Kernel.Proofs.Direct.UserCopy.Leaf (addRax)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

theorem ip205590 : Site 0x205590 (addRax 0x48 0x1000) :=
  ⟨UserCopy.Leaf.addRax_ok _ _ (by unfold RexWPrefix; decide),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207b40 : Site 0x207b40 (addRax 0x48 0x200000) :=
  ⟨UserCopy.Leaf.addRax_ok _ _ (by unfold RexWPrefix; decide),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

variable {x : View} {i stop : Nat}

theorem end4K (le : i ≤ stop) (bound : stop ≤ 16384) :
    condHolds 3#4 (cmpSpec (cursor4K i) (cursor4K stop)) = decide (i = stop) := by
  have cmp : condHolds 3#4 (cmpSpec (cursor4K i) (cursor4K stop)) =
      decide ((cursor4K stop).toNat ≤ (cursor4K i).toNat) := PrepParams.cmp_jae _ _
  apply Bool.eq_iff_iff.mpr
  simp only [cmp,cursor4K_nat (Nat.le_trans le bound),cursor4K_nat bound,decide_eq_true_eq]
  omega

theorem end2M (le : i ≤ stop) (bound : stop ≤ 16384) :
    condHolds 3#4 (cmpSpec (cursor2M i) (cursor2M stop)) = decide (i = stop) := by
  have cmp : condHolds 3#4 (cmpSpec (cursor2M i) (cursor2M stop)) =
      decide ((cursor2M stop).toNat ≤ (cursor2M i).toNat) := PrepParams.cmp_jae _ _
  apply Bool.eq_iff_iff.mpr
  simp only [cmp,cursor2M_nat (Nat.le_trans le bound),cursor2M_nat bound,decide_eq_true_eq]
  omega

structure Advanced (x : View) (pc va : Addr) (y : View) : Prop where
  rip : y.pc = pc
  value : y.regs[0] = va
  regs : KeepsRegs [0] x.regs y.regs
  ram : y.ram = x.ram

theorem advance4K (lt : i < stop) (bound : stop ≤ 16384) (ip : x.pc = 0x205590)
    (va : x.regs[0] = cursor4K i) (endpt : x.regs[1] = cursor4K stop) :
    Cert 3 x (Advanced x (if i+1 = stop then 0x2055ef else 0x20559b) (cursor4K (i+1))) := by
  apply Cert.atPc ip
  slot_step ip205590 with [addRax,va,inc4K]
  slot_step ip205596 with [endpt]
  refine Cert.jcc ip205599 0x2055ef 0x20559b (by decide +kernel) rfl (by decide) rfl ?_
  direct_normalize
  apply Cert.done
  refine ⟨?_,?_,?_,rfl⟩
  · simp only [end4K (show i+1 ≤ stop from lt) bound,decide_eq_true_eq]
  · simp
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne]

theorem advance2M (lt : i < stop) (bound : stop ≤ 16384) (ip : x.pc = 0x207b40)
    (va : x.regs[0] = cursor2M i) (endpt : x.regs[6] = cursor2M stop) :
    Cert 3 x (Advanced x (if i+1 = stop then 0x207b76 else 0x207b4b) (cursor2M (i+1))) := by
  apply Cert.atPc ip
  slot_step ip207b40 with [addRax,va,inc2M]
  slot_step ip207b46 with [endpt]
  refine Cert.jcc ip207b49 0x207b76 0x207b4b (by decide +kernel) rfl (by decide) rfl ?_
  direct_normalize
  apply Cert.done
  refine ⟨?_,?_,?_,rfl⟩
  · simp only [end2M (show i+1 ≤ stop from lt) bound,decide_eq_true_eq]
  · simp
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne]

end Kernel.Proofs.Direct.SlotModel.UserAlloc
