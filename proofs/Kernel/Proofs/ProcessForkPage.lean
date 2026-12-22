import Kernel.Proofs.ProcessForkTrack

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

copy_replay Kernel.Proofs.ForkBody [
  Kernel.Proofs.Direct.SlotModel.ForkTame.Stamped =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.OtherSite,
  Kernel.Proofs.Direct.SlotModel.ForkTame.TCert =>
    Kernel.Proofs.Direct.SlotModel.ForkTame.TCertF,
  Kernel.Proofs.Direct.SlotModel.ForkTame.mark =>
    Kernel.Proofs.Direct.SlotModel.ForkTame.markF,
  Kernel.Proofs.Direct.SlotModel.ForkTame.stampSiteRX =>
    Kernel.Proofs.Direct.SlotModel.ForkTame.stampSiteF
] in Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.UserImage.Page.Loop.tail

namespace Kernel.Proofs.Direct.SlotModel
namespace UserImage.Page
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable SlotMap Kernel.Spec.World
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Kernel.Proofs.Direct.UserImage.Page (Loop off_dma offset offset_add write)
open Kernel.Proofs.Direct.SlotModel.HighCert (FTrackKF ForkKT)
variable {world : InitialWorld} {D : Addr → Prop} {C : Prop}
variable {s ret dst d src a : Addr} {x y : View} {i : Nat} {J : Addr → UInt8 → Prop}

theorem cycle_forkF (h : Kernel.Proofs.Direct.UserImage.Page.Caller s ret dst d src a x)
    (hs : Caller s ret dst d src a x)
    (source : HighCert.OffKey world a 4096) (dest : HighCert.OffKey world d 4096)
    (sourceOff : C → ∀ k, k < 4096 → ¬ ForkTame.ServiceByte (a + bump k))
    (destOff : C → ∀ k, k < 4096 → ¬ ForkTame.ServiceByte (d + bump k))
    (log : ∀ k, k < 4096 → ∀ v, peek x.ram (a + bump k) = some v → J (d + bump k) v)
    (destK : ∀ k, k < 4096 → ¬ ForkKT (d + bump k))
    (hi : i < 512) (l : Loop s dst d src a x i y) :
    FTrackKF world C D J 5 y (Loop s dst d src a x (i+1)) := by
  have pc : y.pc = 0x206fd0 := l.pc.trans (by simp [Kernel.Proofs.Direct.UserImage.Page.next,Nat.ne_of_lt hi])
  have rd : HighCert.Read y.ram (offset src i) (offset a i) 8 :=
    ⟨.inl (h.source.sub (8*i) 8 (by omega)), fun j hj => (l.backed h hi j hj).1⟩
  have wr : HighCert.Store y.ram (offset dst i) (offset d i) 8 :=
    ⟨.inl (h.dest.sub (8*i) 8 (by omega)), fun j hj => (l.backed h hi j hj).2⟩
  apply FTrackKF.atPc pc
  refine HighCert.ForkTrackF.memory (HighCert.ip206fd0 _ (off_dma h.source hi))
    (HighCert.Form.load64_public _ _ _ (source.sub (8*i) 8 (by omega)))
    (fun hc _ => ForkTame.load64 _ _ _ _ _ fun j hj => by
      rw [offset_add]; exact sourceOff hc (8*i+j) (by omega)) (by unfold ProcessFiles.Before; decide) (fun _ => rfl) rfl ?_ ?_ ?_
    fun _ => ?_
  · change HighCert.Read y.ram (y.regs[0] + (y.regs[2] <<< 3) + 0#64) (offset a i) 8
    rw [l.source,l.index,scaled,BitVec.add_zero]
    exact rd
  · intro _ _ _ mem
    exact False.elim (List.not_mem_nil mem)
  · intro _ _ _ mem
    exact False.elim (List.not_mem_nil mem)
  refine HighCert.ForkTrackF.memory (HighCert.ip206fd4 _ (off_dma h.dest hi))
    (HighCert.Form.store64_public _ _ _ (dest.sub (8*i) 8 (by omega)))
    (fun hc _ => ForkTame.store64 _ _ _ _ _ fun j hj => by
      rw [offset_add]; exact destOff hc (8*i+j) (by omega)) (by unfold ProcessFiles.Before; decide) (fun _ => rfl) rfl ?_ ?_ ?_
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
  apply FTrackKF.ofAvoid
  change Kernel.Proofs.Direct.SlotModel.ForkTame.TCertF 3 ⟨0x206fd8, Vector.set y.regs 6 (memLoad y.ram (offset a i) 64),
    y.flags,write d a i y.ram⟩ _
  refine Kernel.Proofs.ForkBody.Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.UserImage.Page.Loop.tail hs l hi rfl
    (fun j hj free => ?_) rfl
  have ne : 6 ≠ j := fun e => free (by simp [e])
  simp [ne]

end UserImage.Page
end Kernel.Proofs.Direct.SlotModel
