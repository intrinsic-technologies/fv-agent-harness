import Kernel.Proofs.HighCopySlotFill

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {s ret a : Addr} {n m : Nat} {x : View} {Q : View → Prop}

theorem Fill.Caller.direct (h : Fill.Caller s ret a n x)
    (lo : 0x1220000 ≤ s.toNat) (hi : s.toNat + 16 ≤ 0x1240000)
    (dlo : n ≠ 0 → 0x20d210 ≤ a.toNat) (dhi : n ≠ 0 → a.toNat + n ≤ 0x62a9f0) :
    Direct.Fill.Caller s ret a n x := by
  refine ⟨h.pc,h.sp,h.arg,h.len,fun ne => ?_,?_,h.disjoint,h.target,h.fetch⟩
  · have l := dlo ne
    have u := dhi ne
    exact ⟨by omega,by omega,fun _ pl pu => .inl ⟨by omega,by omega⟩⟩
  · exact ⟨by omega,by omega,fun _ pl pu => .inr (.inl ⟨by omega,by omega⟩)⟩

end Kernel.Proofs.Direct.SlotModel
