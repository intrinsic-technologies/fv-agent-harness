import Kernel.Proofs.FamilyForkTameTables
import Kernel.Proofs.HighCertPublicCopy

namespace Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace UserImage.Page
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Direct.UserImage.Page (Entered high_test linear)
variable {s ret dst d src a : Addr} {x y : View}

theorem enterK (h : Caller s ret dst d src a x) (lo : 0x1220000 ≤ s.toNat)
    (hi : s.toNat + 8 ≤ 0x1240000) :
    Kernel.Proofs.Direct.SlotModel.ForkTame.TCert 15 x (Entered s dst src x) := by
  have top : Inside Workspace s 8 :=
    ⟨by have := h.stack.1; omega,h.stack.2.1,fun p lo hi => h.stack.2.2 p lo (by omega)⟩
  have sp : x.regs[4]-8#64 = s := by rw [h.sp]; exact BitVec.add_sub_cancel _ _
  have addDst : d + 0xffff800000000000#64 = dst := (BitVec.add_comm ..).trans (linear h.dest)
  apply AvoidCert.atPc h.pc
  tame_step ip206f90 with [sp]
  all_goals try (slot_guard [sp]; done)
  all_goals try exact Kernel.Proofs.Direct.SlotModel.ForkTame.above lo (by omega)
  tame_step ip206f91 with [sp]
  tame_step ip206f94 with [sp]
  tame_step ip206f97 with [sp,h.dstArg,h.srcArg,high_test h.source,high_test h.dest,addDst,linear h.source]
  tame_step ip206f9b with [sp,h.dstArg,h.srcArg,high_test h.source,high_test h.dest,addDst,linear h.source]
  tame_step ip206fa5 with [sp,h.dstArg,h.srcArg,high_test h.source,high_test h.dest,addDst,linear h.source]
  tame_step ip206fa9 with [sp,h.dstArg,h.srcArg,high_test h.source,high_test h.dest,addDst,linear h.source]
  tame_step ip206fac with [sp,h.dstArg,h.srcArg,high_test h.source,high_test h.dest,addDst,linear h.source]
  tame_step ip206fb0 with [sp]
  tame_step ip206fb3 with [sp,h.dstArg,h.srcArg,high_test h.source,high_test h.dest,addDst,linear h.source]
  tame_step ip206fb7 with [sp,h.dstArg,h.srcArg,high_test h.source,high_test h.dest,addDst,linear h.source]
  tame_step ip206fba with [sp,h.dstArg,h.srcArg,high_test h.source,high_test h.dest,addDst,linear h.source]
  tame_step ip206fbd with [sp,h.dstArg,h.srcArg,high_test h.source,high_test h.dest,addDst,linear h.source]
  tame_step ip206fc1 with [sp]
  tame_step ip206fc3 with [sp]
  all_goals try direct_regs [Direct.Form.nop,nopMemLen]
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_⟩
  · simp
  · simp
  · simp
  · simp
  · intro j hj free
    simp at free
    obtain ⟨r0,r1,r2,r4,r5⟩ := free
    simp [Ne.symm r0,Ne.symm r1,Ne.symm r2,Ne.symm r4,Ne.symm r5]
  · rfl

end UserImage.Page
end Kernel.Proofs.Direct.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.ForkTame
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option Elab.async false
fork_tame SlotModel.UserImage.Page.restore
fork_tame SlotModel.UserImage.Page.Loop.tail
end Kernel.Proofs.Direct.SlotModel.ForkTame

namespace Kernel.Proofs.Direct.SlotModel
namespace UserImage.Page
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable SlotMap Kernel.Spec.World
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Kernel.Proofs.Direct.UserImage.Page (Loop off_dma offset offset_add write)
open Kernel.Proofs.Direct.SlotModel.HighCert (FTrackK ForkKT)
variable {world : InitialWorld} {D : Addr → Prop} {C : Prop}
variable {s ret dst d src a : Addr} {x y : View} {i : Nat} {J : Addr → UInt8 → Prop}

theorem cycle_forkK (h : Kernel.Proofs.Direct.UserImage.Page.Caller s ret dst d src a x)
    (hs : Caller s ret dst d src a x)
    (source : HighCert.OffKey world a 4096) (dest : HighCert.OffKey world d 4096)
    (sourceOff : C → ∀ k, k < 4096 → ¬ ForkTame.ServiceByte (a + bump k))
    (destOff : C → ∀ k, k < 4096 → ¬ ForkTame.ServiceByte (d + bump k))
    (log : ∀ k, k < 4096 → ∀ v, peek x.ram (a + bump k) = some v → J (d + bump k) v)
    (destK : ∀ k, k < 4096 → ¬ ForkKT (d + bump k))
    (hi : i < 512) (l : Loop s dst d src a x i y) :
    FTrackK world C D J 5 y (Loop s dst d src a x (i+1)) := by
  have pc : y.pc = 0x206fd0 := l.pc.trans (by simp [Kernel.Proofs.Direct.UserImage.Page.next,Nat.ne_of_lt hi])
  have rd : HighCert.Read y.ram (offset src i) (offset a i) 8 :=
    ⟨.inl (h.source.sub (8*i) 8 (by omega)), fun j hj => (l.backed h hi j hj).1⟩
  have wr : HighCert.Store y.ram (offset dst i) (offset d i) 8 :=
    ⟨.inl (h.dest.sub (8*i) 8 (by omega)), fun j hj => (l.backed h hi j hj).2⟩
  apply FTrackK.atPc pc
  refine HighCert.ForkTrack.memory (HighCert.ip206fd0 _ (off_dma h.source hi))
    (HighCert.Form.load64_public _ _ _ (source.sub (8*i) 8 (by omega)))
    (fun hc _ => ForkTame.load64 _ _ _ _ _ fun j hj => by
      rw [offset_add]; exact sourceOff hc (8*i+j) (by omega)) (by decide) (fun _ => rfl) rfl ?_ ?_ ?_
    fun _ => ?_
  · change HighCert.Read y.ram (y.regs[0] + (y.regs[2] <<< 3) + 0#64) (offset a i) 8
    rw [l.source,l.index,scaled,BitVec.add_zero]
    exact rd
  · intro _ _ _ mem
    exact False.elim (List.not_mem_nil mem)
  · intro _ _ _ mem
    exact False.elim (List.not_mem_nil mem)
  refine HighCert.ForkTrack.memory (HighCert.ip206fd4 _ (off_dma h.dest hi))
    (HighCert.Form.store64_public _ _ _ (dest.sub (8*i) 8 (by omega)))
    (fun hc _ => ForkTame.store64 _ _ _ _ _ fun j hj => by
      rw [offset_add]; exact destOff hc (8*i+j) (by omega)) (by decide) (fun _ => rfl) rfl ?_ ?_ ?_
    fun _ => ?_
  all_goals simp only [Kernel.Proofs.Direct.SlotModel.HighCert.Form.store64,Kernel.Proofs.Direct.HighCert.Form.store64,Kernel.Proofs.Direct.HighCert.Form.load64]
  all_goals direct_wide
  · rw [l.dest,l.index,scaled]
    exact wr
  · intro _ p v mem _
    change (p,v) ∈ (Write.store (offset d i) (memLoad y.ram (offset a i) 64)).journal at mem
    obtain ⟨k,hk,rfl,eq⟩ := l.log h hi mem
    exact log k hk _ eq
  · intro _ p v mem
    change (p,v) ∈ (Write.store (offset d i) (memLoad y.ram (offset a i) 64)).journal at mem
    obtain ⟨k,hk,rfl,_⟩ := l.log h hi mem
    exact destK k hk
  apply FTrackK.ofAvoid
  change Kernel.Proofs.Direct.SlotModel.ForkTame.TCert 3 ⟨0x206fd8, Vector.set y.regs 6 (memLoad y.ram (offset a i) 64),
    y.flags,write d a i y.ram⟩ _
  refine Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.UserImage.Page.Loop.tail hs l hi rfl
    (fun j hj free => ?_) rfl
  have ne : 6 ≠ j := fun e => free (by simp [e])
  simp [ne]

end UserImage.Page
end Kernel.Proofs.Direct.SlotModel
