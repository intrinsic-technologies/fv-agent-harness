import Kernel.Proofs.SlotPhysTrack

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure PtrCall (i : Fin 16) (va ret : Addr) (x : View) : Prop where
  pc : x.pc = 0x205970
  sp : x.regs[4] = 0x123fe98
  fetch : memLoad x.ram 0x123fe98 64 = ret
  low : ret.toNat < 2^30
  proc : x.regs[7] = Kernel.Spec.Guarantees.Transport.proc .pinned i
  src : x.regs[2] = va
  len : x.regs[1] = 8
  dst : x.regs[6] = 0x123fec0
  layout : Direct.UserMap.LayoutWords x.ram
  tree : UserState.Tree x.ram i
  backed : UserRun.SlotBacked x.ram i
  present : ∀ j, j < 8 → (peek x.ram (0x123fec0 + bump j)).isSome

theorem stack_inside (a : Addr) (n : Nat) (lo : 0x1220000 ≤ a.toNat)
    (hi : a.toNat + n ≤ 0x1240000) : Inside Workspace a n :=
  ⟨by omega,by omega,fun _ _ _ => .inr (.inl ⟨by omega,by omega⟩)⟩

theorem ptr_keep_low {p : Addr} (h : StackCopy.PhysKeep p) : p.toNat < 0x62a9e2 := by
  rcases h.region with c | r | r
  · rcases c with tk | cb
    · rcases StackCopy.TimeKeep.region tk with r | r <;> omega
    · rcases cb with w | w <;> unfold Window at w <;> omega
  · omega
  · omega

theorem PtrCall.request {i : Fin 16} {va ret : Addr} {x : View} (h : PtrCall i va ret x) :
    UserCopy.Bulk.Request x.ram false i va 8 0x123fe50 ret x := by
  have e : (0x123fe50 : Addr) + 72 = 0x123fe98 := by decide
  refine ⟨⟨by rw [h.pc]; rfl,by rw [h.sp,e],stack_inside 0x123fe50 80 (by decide) (by decide),
    by rw [e]; exact h.fetch,h.low⟩,h.proc,?_,h.len,h.layout,Frame.refl _,by decide,by decide⟩
  simp [Direct.UserCopy.Bulk.user,h.src]

theorem PtrCall.low' {i : Fin 16} {va ret : Addr} {x : View} (h : PtrCall i va ret x) :
    UserCopy.Bulk.Low i 0x123fec0 8 0x123fe50 x.ram :=
  ⟨h.tree,h.backed,stack_inside 0x123fec0 8 (by decide) (by decide),by decide,by decide,
    fun j hj => h.present j (by simpa using hj)⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
