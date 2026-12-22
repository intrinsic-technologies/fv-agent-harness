import Kernel.Proofs.RandomRunGenerate
import Kernel.Proofs.RandomRunAccess
import Kernel.Proofs.UserStateRegion
import Kernel.Proofs.UserMapRunLayout
import Kernel.Proofs.UserRunBacking

namespace Kernel.Proofs.Direct.RandomRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def protectedByCall (n : Nat) (p : Addr) :=
  ¬Window 0x123fdc0 344 p ∧ Rng.OutsideState p ∧ outsideBuffer n p

def protectedByCopy (i : Fin 16) (p : Addr) :=
  ¬Window 0x123fe40 88 p ∧ ¬(c6iMetalLayout.slotRange i).contains p

def protectedByReturn (i : Fin 16) (n : Nat) (p : Addr) :=
  protectedByCall n p ∧ ¬(c6iMetalLayout.slotRange i).contains p

structure AtCopy (x y : View) : Prop where
  pc : y.pc = 0x205b90
  sp : y.regs[4] = 0x123fe98
  target : memLoad y.ram 0x123fe98 64 = 0x206cf1
  proc : y.regs[7] = x.regs[7]
  dst : y.regs[6] = x.regs[6]
  src : y.regs[2] = 0x629980
  len : y.regs[1] = bump (capped x.regs[2])
  size : y.regs[3] = bump (capped x.regs[2])
  words : UserCopy.Words 0x123fee8 0x200cae x y.ram
  counter : memLoad y.ram 0x629960 64 = 0
  zero : Bytes y.ram 0x123fea0 64 (fun _ => 0)
  frame : Frame (protectedByCall (capped x.regs[2])) x.ram y.ram

def toCopyCost (n : Nat) := 3 + ((fillCost n + 1569) + 4)

variable {x y z t u : View} {i : Fin 16} {n : Nat}

theorem fillPc_eq (v : Addr) :
    (if v = 0 then 0x206c7b#64 else 0x206c13#64) = fillPc (capped v) := by
  by_cases eq : v = 0
  · simp [eq,fillPc,capped]
  have ne : v.toNat ≠ 0 := fun e => eq (BitVec.eq_of_toNat_eq e)
  have pos : 0 < capped v := Nat.lt_min.mpr ⟨Nat.pos_of_ne_zero ne,by decide⟩
  rw [ite_eq_right eq,fillPc,ite_eq_right (Nat.ne_of_gt pos)]; rfl

theorem copyState (h : Checked x 0 y) (s : GenerationStart y z)
    (g : Generated z (capped x.regs[2]) t) (c : CopyCall t u) : AtCopy x u := by
  have hn := capped_bound x.regs[2]
  have wordFrame : Frame (Window 0x123fee8 56) y.ram u.ram := by
    refine Frame.trans (m' := z.ram) ?_ ((g.frame.mono ?_).trans ?_)
    · rw [s.ram]
      apply away _ 0x123fee0 _ (by decide)
      intro p hp
      unfold Window at *
      omega
    · intro p hp
      unfold outsideGenerator outsideScratch Rng.OutsideState outsideBuffer Window at *
      omega
    · rw [c.ram]
      apply away _ 0x123fe98 _ (by decide)
      intro p hp
      unfold Window at *
      omega
  have frame : Frame (protectedByCall (capped x.regs[2])) x.ram u.ram := by
    refine (h.frame.mono ?_).trans (Frame.trans (m' := z.ram) ?_ ((g.frame.mono ?_).trans ?_))
    · intro p hp
      have cut := hp.1
      unfold beforeGeneration Window at *
      omega
    · rw [s.ram]
      apply away _ 0x123fee0 _ (by decide)
      intro p hp outside
      exact outside.1 (by unfold Window at *; omega)
    · intro p hp
      refine ⟨?_,hp.2⟩
      have cut := hp.1
      unfold outsideScratch Window at *
      omega
    · rw [c.ram]
      apply away _ 0x123fe98 _ (by decide)
      intro p hp outside
      exact outside.1 (by unfold Window at *; omega)
  refine ⟨c.pc,c.sp,?_,?_,?_,c.src,c.len.trans g.size,c.size.trans g.size,
    h.words.frame syscallStack wordFrame,?_,?_,frame⟩
  · rw [c.ram,word64_at]; rfl
  · rw [c.proc,g.proc,s.regs,h.proc]
  · rw [c.dst,g.user,s.ram,word64_at,h.user]
  · rw [c.ram,read_past _ _ _ _ _ (by decide),g.counter]
  · rw [c.ram]
    apply Bytes.frame g.zero (P := Window 0x123fea0 64) _ (by decide) (fun _ hp => hp)
    apply away _ 0x123fe98 _ (by decide)
    intro p hp
    unfold Window at *
    omega

theorem toCopy (h : Checked x 0 y) : Cert (toCopyCost (capped x.regs[2])) y (AtCopy x) := by
  have pc : y.pc = 0x206c0a := h.pc
  refine (checkLength pc h.bp).bind (m := (fillCost (capped x.regs[2]) + 1569) + 4)
    fun z s => ?_
  have ip : z.pc = fillPc (capped x.regs[2]) := by rw [s.pc,h.len]; exact fillPc_eq _
  refine (generate ip (by rw [s.regs,h.sp]) (by rw [s.regs,h.bp])
    (by rw [s.regs,h.size]) (capped_bound _)).bind (m := 4) fun _ g => ?_
  exact (copyCall g.pc g.sp).weaken fun _ c => copyState h s g c

theorem AtCopy.resources (h : AtCopy x y) (proc : x.regs[7] = Transport.proc KernelLinkMap.pinned i)
    (layout : UserMap.LayoutWords x.ram) (tree : UserState.Tree x.ram i)
    (backed : UserRun.SlotBacked x.ram i) :
    y.regs[7] = Transport.proc KernelLinkMap.pinned i ∧ UserMap.LayoutWords y.ram ∧
    UserState.Tree y.ram i ∧ UserRun.SlotBacked y.ram i := by
  have hn := capped_bound x.regs[2]
  refine ⟨h.proc.trans proc,layout.frame (h.frame.mono ?_),tree.frame (h.frame.mono ?_),
    backed.frame (h.frame.mono ?_)⟩
  · intro p hp
    unfold UserMap.layoutArea protectedByCall Rng.OutsideState outsideBuffer Window at *
    omega
  · intro p hp
    have area := UserState.pages_area i p hp
    unfold BootPT.area protectedByCall Rng.OutsideState outsideBuffer Window at *
    omega
  · intro p hp
    have high := UserState.slot_high (s := i) hp
    unfold protectedByCall Rng.OutsideState outsideBuffer Window
    omega

structure Answer (i : Fin 16) (x y : View) : Prop extends Returned x y where
  result : y.regs[0] = fault ∨ y.regs[0] = bump (capped x.regs[2])
  active : y.regs[0] ≠ park
  frame : Frame (protectedByReturn i (capped x.regs[2])) x.ram y.ram

theorem deniedAnswer (i : Fin 16) (h : Denied x y) : Answer i x y := by
  refine ⟨h.1,.inl h.2.1,h.2.2.1,h.2.2.2.mono ?_⟩
  intro p hp
  have cut := hp.1.1
  unfold beforeGeneration Window at *
  omega

theorem fromCopy (h : AtCopy x y) (pc : z.pc = 0x206cf1) (sp : z.regs[4] = 0x123fea0)
    (bx : z.regs[3] = y.regs[3]) (fr : Frame (protectedByCopy i) y.ram z.ram) :
    Cert 11 z (Answer i x) := by
  have words := h.words.frame syscallStack (fr.mono (Q := Window 0x123fee8 56) (by
    intro p hp
    unfold protectedByCopy Window at *
    refine ⟨by omega,fun slot => ?_⟩
    have high := UserState.slot_high slot
    omega))
  refine (copyResult pc).bind (m := 8) fun t res => ?_
  have saved : UserCopy.Words 0x123fee8 0x200cae x t.ram := by rw [res.ram]; exact words
  apply (finish res.pc (res.sp.trans sp) saved).weaken
  intro u hu
  have value : u.regs[0] = fault ∨ u.regs[0] = bump (capped x.regs[2]) := by
    rw [hu.2.1,res.value,bx,h.size]
    split <;> simp
  refine ⟨hu.1,value,noPark value,?_⟩
  rw [hu.2.2,res.ram]
  refine (h.frame.mono fun _ hp => hp.1).trans (fr.mono ?_)
  intro p hp
  have cut := hp.1.1
  exact ⟨by unfold Window at *; omega,hp.2⟩

end Kernel.Proofs.Direct.RandomRun
