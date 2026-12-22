import Kernel.Proofs.ProcessRunClose

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun
open FsRecovery.Close (Room Valid)
open Kernel.Proofs.Direct.SlotModel.FaultDispatch (ExitStack Resources records)
open Direct.FsRun (poolWords pool_size)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {i s : Fin 16} {a ret : Addr} {x y z : View} {m n : Ram}

theorem HandlesDone.cwd_eq (h : HandlesDone x i a ret y) (ha : ExitStack a) :
    cwd y.ram i = cwd x.ram i := by
  have st := Room.next (n := 72) (exit_room ha)
  have fr : Frame (Window (0x20d210 + 912*i.val) 776) x.ram y.ram := by
    refine Frame.trans ((close_frame ha x).mono ?_) ((h.effect.proc st).mono fun _ hp => ⟨i,hp⟩)
    intro p hp
    have := ha.lo
    have := ha.word
    unfold Window at *
    omega
  apply fr.load
  unfold Inside Window
  rw [field_nat i (by decide)]
  exact ⟨by omega,by omega,fun _ _ _ => ⟨by omega,by omega⟩⟩

theorem HandlesDone.valid (h : HandlesDone x i a ret y) (ha : ExitStack a)
    (r : Resources i x.ram) : Valid poolWords y.ram := by
  have v := close_resources ha r
  exact h.effect.valid (Room.next (n := 72) (exit_room ha)) ⟨v.fd,v.balanced,v.ramfs⟩

theorem DirectoryDone.stack (h : DirectoryDone y i a poolWords z) (ha : ExitStack a)
    (small : (cwd y.ram i).toNat < 256) :
    Frame (fun p => a.toNat ≤ p.toNat) y.ram z.ram := by
  have st := (Room.next (n := 72) (exit_room ha)).inode (by decide)
  have := ha.lo
  have := ha.word
  refine Frame.trans ((drop_frame (exit_room ha) small).mono ?_) ((h.effect.frame small st).mono ?_)
  · intro p hp
    unfold outsideDrop Window
    refine ⟨?_,?_,?_⟩ <;> omega
  · intro p hp
    exact ⟨.inr (by omega),.inr (by omega)⟩

def releaseCost (x : View) (i : Fin 16) (a : Addr) :=
  (14 + closeCost x i a) + directoryCost (closedRam x i a) i a (a+32)

structure Released (x : View) (i : Fin 16) (a ret : Addr) (z : View) : Prop where
  pc : z.pc = 0x200fbd
  sp : z.regs[4] = a
  regs : ExitRegs i (exitStatus x) z.regs
  bp : z.regs[5] = a+32
  r12 : z.regs[12] = x.regs[12]
  r13 : z.regs[13] = x.regs[13]
  saved : ExitSaved x.regs a ret z.ram
  trace : ∃ y, HandlesDone x i a ret y ∧ (cwd y.ram i).toNat < 256 ∧ DirectoryDone y i a poolWords z

theorem exit_release (pc : x.pc = 0x200f70) (sp : x.regs[4] = a+40)
    (arg : x.regs[7] = entryAddr i) (ha : ExitStack a) (fetch : memLoad x.ram (a+40) 64 = ret)
    (r : Resources i x.ram) : Cert (releaseCost x i a) x (Released x i a ret) := by
  unfold releaseCost
  apply (exit_handles pc sp arg ha fetch r).bind
  intro y h
  have small : (cwd y.ram i).toNat < 256 := by rw [h.cwd_eq ha]; exact r.cwd
  have step := exit_directory h.pc h.sp h.regs.proc (exit_room ha) small
    (Nat.le_of_lt pool_size.2.2) (h.valid ha r).inv
  rw [h.ram,h.bp] at step
  apply step.weaken
  intro z hz
  refine ⟨hz.pc,hz.sp,h.regs.keep hz.keep,(hz.keep 5 (by decide) (by decide)).trans h.bp,
    (hz.keep 12 (by decide) (by decide)).trans h.r12,
    (hz.keep 13 (by decide) (by decide)).trans h.r13,?_,y,h,small,hz⟩
  exact h.saved.frame (exit_area ha) ((hz.stack ha small).mono fun _ hp => hp.1)

def releaseFixed (i : Fin 16) (a p : Addr) :=
  (p.toNat < 0x211d60 ∨ 0x629300 ≤ p.toNat) ∧
  ¬ Window (a.toNat - 80) 120 p ∧
  ¬ Window (0x20d210 + 912*i.val + 724) 4 p ∧
  FsRecovery.Close.OutsideTable i p

theorem Released.frame (h : Released x i a ret z) (ha : ExitStack a) :
    Frame (releaseFixed i a) x.ram z.ram := by
  obtain ⟨y,hc,small,hd⟩ := h.trace
  have st := Room.next (n := 72) (exit_room ha)
  have := ha.lo
  have := ha.word
  have := (st.inode (by decide)).prev
  refine Frame.trans ((close_frame ha x).mono ?_)
    (Frame.trans ((hc.effect.frame st).mono ?_) (Frame.trans
      ((drop_frame (exit_room ha) small).mono ?_) ((hd.effect.frame small (st.inode (by decide))).mono ?_)))
  · rintro p ⟨_,apart,_⟩
    unfold Window at apart ⊢
    omega
  · rintro p ⟨low,apart,_,fd⟩
    unfold Window at apart
    refine ⟨?_,fd,fun _ => ?_,?_,fun _ => ?_⟩ <;> omega
  · rintro p ⟨low,apart,off,_⟩
    refine ⟨off,?_,?_⟩ <;> unfold Window at apart ⊢ <;> omega
  · rintro p ⟨low,apart,_⟩
    unfold Window at apart
    constructor <;> omega

theorem Released.stack (h : Released x i a ret z) (ha : ExitStack a) :
    Frame (fun p => a.toNat + 40 ≤ p.toNat) x.ram z.ram := by
  apply (h.frame ha).mono
  intro p hp
  have := ha.lo
  unfold releaseFixed FsRecovery.Close.OutsideTable Window
  refine ⟨?_,?_,?_,?_⟩ <;> omega

theorem Released.guards (h : Released x i a ret z) (ha : ExitStack a) :
    Frame SysTransition.GuardBytes x.ram z.ram := by
  apply (h.frame ha).mono
  intro p hp
  have := ha.lo
  unfold releaseFixed FsRecovery.Close.OutsideTable Window
  rcases hp with cur | ⟨t,role⟩
  · unfold Window at cur
    refine ⟨?_,?_,?_,?_⟩ <;> omega
  · unfold Window at role
    refine ⟨?_,?_,?_,?_⟩ <;> omega

theorem Released.paging (h : Released x i a ret z) (ha : ExitStack a)
    (old : Paging.LayoutWords x.ram) : Paging.LayoutWords z.ram := by
  apply old.frame
  apply (h.frame ha).mono
  intro p hp
  have := ha.lo
  unfold inData at hp
  unfold releaseFixed FsRecovery.Close.OutsideTable Window
  refine ⟨?_,?_,?_,?_⟩ <;> omega

theorem Released.cr3 (h : Released x i a ret z) (ha : ExitStack a) :
    memLoad z.ram (Direct.UserMap.cr3Addr i) 64 = memLoad x.ram (Direct.UserMap.cr3Addr i) 64 := by
  apply (h.frame ha).load
  unfold Inside
  rw [Direct.UserMap.cr3_nat]
  refine ⟨by omega,by omega,?_⟩
  intro p lo hi
  have := ha.lo
  unfold releaseFixed FsRecovery.Close.OutsideTable Window
  refine ⟨?_,?_,?_,?_⟩ <;> omega

end Kernel.Proofs.Direct.SlotModel.ProcessRun
