import Kernel.Proofs.RandomRunBlockFrame
import Kernel.Proofs.RandomRunCall
import Kernel.Proofs.RandomRunClear
import Kernel.Proofs.RandomRunRekey

namespace Kernel.Proofs.Direct.RandomRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def outsideScratch (p : Addr) := ¬Window 0x123fdc0 288 p
def outsideCall (p : Addr) := outsideScratch p ∧ ¬Window 0x629960 8 p

structure Invoked (x : View) (ret ctr : Addr) (y : View) : Prop where
  call : BlockCall ret y
  arg : y.regs[7] = ctr
  bx : y.regs[3] = x.regs[3]
  bp : y.regs[5] = x.regs[5]
  r12 : y.regs[12] = x.regs[12]
  r13 : y.regs[13] = x.regs[13]
  r15 : y.regs[15] = x.regs[15]
  mem : y.ram = memStore (memStore x.ram 0x629960 (ctr+1)) 0x123fe98 ret

structure AfterBlock (x : View) (ret ctr : Addr) (y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = 0x123fea0
  bx : y.regs[3] = x.regs[3]
  bp : y.regs[5] = x.regs[5]
  r12 : y.regs[12] = x.regs[12]
  r13 : y.regs[13] = x.regs[13]
  r15 : y.regs[15] = x.regs[15]
  counter : memLoad y.ram 0x629960 64 = ctr+1
  frame : Frame outsideCall x.ram y.ram

variable {x y z : View} {ret ctr : Addr}

theorem invokeData (pc : x.pc = 0x206c35) (sp : x.regs[4] = 0x123fea0)
    (ptr : x.regs[12] = 0x123fea0) :
    Cert 5 x (fun y => Invoked x 0x206c4a x.regs[14] y ∧ y.regs[14] = x.regs[14]+1) := by
  apply Cert.atPc pc
  random_step_block [sp]
  apply Cert.done
  refine ⟨⟨⟨rfl,?_,?_,?_,by decide⟩,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals simp [sp,ptr,word64_at]

theorem invokeKey (pc : x.pc = 0x206c7b) (sp : x.regs[4] = 0x123fea0)
    (bp : x.regs[5] = 0x123ff10) :
    Cert 5 x (Invoked x 0x206c96 (memLoad x.ram 0x629960 64)) := by
  apply Cert.atPc pc
  random_rekey_block [sp,bp]
  apply Cert.done
  refine ⟨⟨rfl,?_,?_,?_,by decide⟩,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [sp,bp,word64_at]

theorem Invoked.afterBlock (h : Invoked x ret ctr y) (b : BlockReturn y ret z) :
    AfterBlock x ret ctr z := by
  refine ⟨b.pc,b.sp,b.bx.trans h.bx,b.bp.trans h.bp,b.r12.trans h.r12,
    b.r13.trans h.r13,b.r15.trans h.r15,?_,?_⟩
  · have area : Inside outsideBlock 0x629960 8 := by
      refine ⟨by decide,by decide,?_⟩
      intro p lo up
      change 0x629960 ≤ p.toNat at lo
      change p.toNat < 0x629968 at up
      unfold outsideBlock outsideOutput Window
      omega
    rw [b.frame.load area,h.mem,read_past _ _ _ _ _ (by decide),word64_at]
  · refine Frame.trans (m' := y.ram) ?_ (b.frame.mono ?_)
    · rw [h.mem]
      refine Frame.afterWrite _ _ _ ?_ (by decide) ?_
      · exact away _ 0x629960 (ctr+1) (by decide) (fun _ hp f => f.2 hp)
      · intro p hp lo up
        change 0x123fe98 ≤ p.toNat at lo
        change p.toNat < 0x123fea0 at up
        exact hp.1 (by unfold Window; omega)
    · intro p hp
      have scratch := hp.1
      unfold outsideBlock outsideOutput outsideScratch Window at *
      omega

structure Scrubbed (x : View) (block : Ram) (y : View) : Prop where
  pc : y.pc = 0x206ce1
  sp : y.regs[4] = 0x123fea0
  size : y.regs[3] = x.regs[3]
  proc : y.regs[15] = x.regs[15]
  user : y.regs[6] = memLoad x.ram 0x123fee0 64
  counter : memLoad y.ram 0x629960 64 = 0
  key : Rng.copied (fresh block 0x123fea0) 8 y.ram
  zero : Bytes y.ram 0x123fea0 64 (fun _ => 0)
  frame : Frame (fun p => outsideScratch p ∧ Rng.OutsideState p) x.ram y.ram

theorem scrub (bp : x.regs[5] = 0x123ff10) (h : AfterBlock x 0x206c96 ctr y) :
    Cert 110 y (Scrubbed x y.ram) := by
  have base := h.bp.trans bp
  refine (rekey (s := 0x123fea0) h.pc base (by direct_bounds) (by decide)).bind
    (m := 67) fun t ht => ?_
  apply (clearBlock ht.pc ((ht.regs 5 (by decide) (by decide)).trans base)).weaken
  intro u hu
  have keep (j : Nat) (hj : j < 32) (h1 : j ∉ [0,1]) (h2 : j ∉ [0,6]) :
      u.regs[j] = y.regs[j] := (hu.regs j hj h2).trans (ht.regs j hj h1)
  refine ⟨hu.pc,(keep 4 (by decide) (by decide) (by decide)).trans h.sp,
    (keep 3 (by decide) (by decide) (by decide)).trans h.bx,
    (keep 15 (by decide) (by decide) (by decide)).trans h.r15,?_,?_,?_,hu.zeros,?_⟩
  · rw [hu.user,ht.frame.load,h.frame.load]
    · refine ⟨by decide,by decide,?_⟩
      intro p lo up
      change 0x123fee0 ≤ p.toNat at lo
      change p.toNat < 0x123fee8 at up
      unfold outsideCall outsideScratch Window
      omega
    · refine ⟨by decide,by decide,?_⟩
      intro p lo up
      change 0x123fee0 ≤ p.toNat at lo
      change p.toNat < 0x123fee8 at up
      unfold Rng.OutsideState Window
      omega
  · rw [hu.frame.load,ht.counter.read]
    refine ⟨by decide,by decide,?_⟩
    intro p lo up
    change 0x629960 ≤ p.toNat at lo
    change p.toNat < 0x629968 at up
    unfold outsideOutput Window
    omega
  · apply Bytes.frame ht.data hu.frame (by decide)
    intro p hp
    unfold outsideOutput Window at *
    omega
  · refine (h.frame.mono ?_).trans
      ((ht.frame.mono fun _ f => f.2).trans (hu.frame.mono ?_))
    · intro p hp
      refine ⟨hp.1,?_⟩
      have st := hp.2
      unfold Rng.OutsideState Window at *
      omega
    · intro p hp
      have scratch := hp.1
      unfold outsideScratch outsideOutput Window at *
      omega

end Kernel.Proofs.Direct.RandomRun
