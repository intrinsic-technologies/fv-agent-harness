import Kernel.Proofs.FamilyVmMapLogged
import Kernel.Proofs.FamilyVmMapLoggedZero
import Kernel.Proofs.HighCopyIngressMap

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.UserMap
open Kernel.Proofs.Direct.HighCopy (ZeroLoop ZeroPost zero_log high_stable)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

abbrev kept := Kernel.Proofs.Registry.PC.Journal.kept

variable {w : InitialWorld} {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {K : Addr → Prop} {n k : Nat} {x : View} {pc : Addr} {Q : View → Prop}

theorem FTrackL.atPc (eq : x.pc = pc) (p : FTrackL w C D J K n ⟨pc,x.regs,x.flags,x.ram⟩ Q) :
    FTrackL w C D J K n x Q := by
  rw [← eq] at p
  exact p

theorem FTrackL.iterate {cost limit : Nat} (I : Nat → View → Prop)
    (body : ∀ {i x}, i < limit → I i x → FTrackL w C D J K cost x (I (i+1)))
    {i x} (left : Nat) (count : i + left = limit) (h : I i x) :
    FTrackL w C D J K (cost * left) x (I limit) := by
  induction left generalizing i x with
  | zero =>
    have eq : i = limit := by omega
    exact .done (eq ▸ h)
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    exact (body (by omega) h).bind fun _ next => ih (by omega) next

theorem startZero {s ret dst d : Addr} {x : View} (h : Kernel.Proofs.Direct.SlotModel.HighCopy.ZeroCaller s ret dst d x)
    (stackS : Inside SlotModel.Workspace s 8) (lo : 0x1220000 ≤ s.toNat) :
    Kernel.Proofs.Registry.PC.Journal.Cert 10 x (ZeroLoop x s dst d 0) := by
  have eq : x.regs[4]-8 = s := by rw [h.sp,BitVec.add_sub_cancel]
  refine (Kernel.Proofs.Registry.PC.Journal.entryZero h.pc h.arg h.high
    (by rw [eq]; exact stackS) (by rw [eq]; exact lo)).weaken fun y e => ?_
  have ram : y.ram = memStore x.ram s x.regs[5] := by rw [e.ram,eq]
  refine ⟨e.pc,e.ptr,e.index,e.stack.trans eq,?_,e.flags,fun f => by contradiction,
    fun _ hi => by omega,?_,?_⟩
  · exact e.regs.mono (by simp)
  · rw [ram]; exact Frame.refl _
  · rw [ram]; exact memStore_isSome _ _ _

end Kernel.Proofs.Direct.SlotModel.HighCert
