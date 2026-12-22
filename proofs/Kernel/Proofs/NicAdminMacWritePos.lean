import Kernel.Proofs.NicAdminMacWriteBody

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {i : Fin 16} {s ret : Addr} {x : View} {n : Nat} {Q : View → Prop}

theorem ATrackTP.pos (h : HighCert.ATrackTP w C K D J n x Q) (no : ¬ Q x) : 0 < n := by
  cases h with
  | done q => exact absurd q no
  | issue => exact Nat.succ_pos _
  | memory => exact Nat.succ_pos _

theorem RawPost.not_entry (src : Source w i s ret x) : ¬ RawPost w x i s ret x := by
  intro hp
  obtain ⟨v,abi⟩ : ∃ v, ABI x (s+80) ret v x :=
    hp.elim (fun q => q.abi) (fun ⟨_,v,q⟩ => ⟨v,q.out⟩)
  have same := congrArg BitVec.toNat (src.call.sp.symm.trans abi.sp)
  have := s.isLt
  simp [BitVec.toNat_add] at same <;> omega

end Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
