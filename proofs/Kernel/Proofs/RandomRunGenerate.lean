import Kernel.Proofs.RandomRunBlock
import Kernel.Proofs.RandomRunExtract
import Kernel.Proofs.RandomRunInvoke

namespace Kernel.Proofs.Direct.RandomRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

theorem ip206c1a : Site 0x206c1a (PrepCert.Form.xor32X 0x45 0xed) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

def outsideData (n : Nat) (p : Addr) := outsideCall p ∧ outsideBuffer n p
def outsideGenerator (n : Nat) (p : Addr) :=
  outsideScratch p ∧ Rng.OutsideState p ∧ outsideBuffer n p

structure Fill (x : View) (n blocks bytes : Nat) (y : View) : Prop where
  pc : y.pc = nextBlock n bytes
  sp : y.regs[4] = 0x123fea0
  bp : y.regs[5] = 0x123ff10
  size : y.regs[3] = bump n
  proc : y.regs[15] = x.regs[15]
  ptr : y.regs[12] = 0x123fea0
  pos : y.regs[13] = bump bytes
  ctr : y.regs[14] = memLoad x.ram 0x629960 64 + bump blocks
  mem : memLoad y.ram 0x629960 64 = y.regs[14]
  frame : Frame (outsideData n) x.ram y.ram

def chunks (n : Nat) := if n = 0 then 0 else (n-1)/64+1
def blockCost (last : Nat) := 1459 + extractCost last
def fillCost (n : Nat) :=
  if n = 0 then 0 else 4 + (blockCost 63 * ((n-1)/64) + blockCost ((n-1)%64))
def fillPc (n : Nat) : Addr := if n = 0 then 0x206c7b else 0x206c13

structure Filled (x : View) (n : Nat) (y : View) : Prop where
  pc : y.pc = 0x206c7b
  sp : y.regs[4] = 0x123fea0
  bp : y.regs[5] = 0x123ff10
  size : y.regs[3] = bump n
  proc : y.regs[15] = x.regs[15]
  ctr : memLoad y.ram 0x629960 64 = memLoad x.ram 0x629960 64 + bump (chunks n)
  frame : Frame (outsideData n) x.ram y.ram

variable {x y z : View} {n b j last : Nat}

theorem fillStart (pos : 0 < n) (pc : x.pc = 0x206c13) (sp : x.regs[4] = 0x123fea0)
    (bp : x.regs[5] = 0x123ff10) (size : x.regs[3] = bump n) :
    Cert 4 x (Fill x n 0 0) := by
  apply Cert.atPc pc
  random_block_ctr []
  reg_step ip206c1a with [PrepCert.Form.xor32X]
  random_block_ptr [bp]
  apply Cert.done
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,Frame.refl _⟩
  · simp [nextBlock,pos]
  · simp [sp]
  · simp [bp]
  · simp [size]
  · simp
  · simp
  · simp [bump]
  · simp [bump]
  · simp

theorem dataBlock (pc : x.pc = 0x206c35) (sp : x.regs[4] = 0x123fea0)
    (ptr : x.regs[12] = 0x123fea0) :
    Cert 1459 x (fun y => AfterBlock x 0x206c4a x.regs[14] y ∧ y.regs[14] = x.regs[14]+1) := by
  refine (invokeData pc sp ptr).bind (m := 1454) fun _ h => ?_
  exact (chacha20Block h.1.call).weaken fun _ block =>
    ⟨h.1.afterBlock block,block.r14.trans h.2⟩

theorem fillBlock (bound : last ≤ 63) (hj : j+last < n) (stop : last = 63 ∨ j+last+1 = n)
    (hn : n ≤ 4096) (h : Fill x n b j y) :
    Cert (blockCost last) y (Fill x n (b+1) (j+last+1)) := by
  have pc : y.pc = 0x206c35 := h.pc.trans (ite_eq_left (by omega))
  refine (dataBlock pc h.sp h.ptr).bind (m := extractCost last) fun t ht => ?_
  obtain ⟨call,ctr⟩ := ht
  have bp := call.bp.trans h.bp
  have size := call.bx.trans h.size
  apply (extractBlock call.pc (call.r13.trans h.pos) bound hj stop hn bp size).weaken
  intro u hu
  have live := (hu.keep 14 (by decide) (by decide)).trans ctr
  refine ⟨hu.ip,(hu.keep 4 (by decide) (by decide)).trans call.sp,
    (hu.keep 5 (by decide) (by decide)).trans bp,(hu.keep 3 (by decide) (by decide)).trans size,
    (hu.keep 15 (by decide) (by decide)).trans (call.r15.trans h.proc),
    (hu.keep 12 (by decide) (by decide)).trans (call.r12.trans h.ptr),hu.pos,?_,?_,?_⟩
  · rw [live,h.ctr,BitVec.add_assoc]
    exact congrArg (fun a => memLoad x.ram 0x629960 64 + a) (bump_next b)
  · rw [live,hu.frame.load,call.counter]
    refine ⟨by decide,by decide,?_⟩
    intro p _ up
    change p.toNat < 0x629968 at up
    unfold outsideBuffer Window
    omega
  · exact h.frame.trans ((call.frame.mono fun _ f => f.1).trans
      (hu.frame.mono fun _ f => f.2))

def full (x : View) (n b : Nat) := Fill x n b (64*b)

theorem fillMore (hb : b < (n-1)/64) (hn : n ≤ 4096) (h : full x n b y) :
    Cert (blockCost 63) y (full x n (b+1)) := by
  unfold full
  rw [show 64*(b+1) = 64*b+63+1 by omega]
  exact fillBlock (by decide) (by omega) (.inl rfl) hn h

theorem fillLast (pos : 0 < n) (hn : n ≤ 4096) (h : full x n ((n-1)/64) y) :
    Cert (blockCost ((n-1)%64)) y (Filled x n) := by
  have eq : 64*((n-1)/64)+(n-1)%64+1 = n := by omega
  have last := fillBlock (j := 64*((n-1)/64)) (last := (n-1)%64) (by omega) (by omega) (.inr eq) hn h
  rw [eq] at last
  apply last.weaken
  intro u hu
  refine ⟨hu.pc.trans (ite_eq_right (Nat.lt_irrefl _)),hu.sp,hu.bp,hu.size,hu.proc,?_,hu.frame⟩
  rw [chunks,ite_eq_right (Nat.ne_of_gt pos)]
  exact hu.mem.trans hu.ctr

theorem fill (pc : x.pc = fillPc n) (sp : x.regs[4] = 0x123fea0) (bp : x.regs[5] = 0x123ff10)
    (size : x.regs[3] = bump n) (hn : n ≤ 4096) : Cert (fillCost n) x (Filled x n) := by
  by_cases empty : n = 0
  · subst n
    apply Cert.done
    exact ⟨pc,sp,bp,size,rfl,by simp [chunks,bump],Frame.refl _⟩
  have pos : 0 < n := Nat.pos_of_ne_zero empty
  rw [fillPc,ite_eq_right empty] at pc
  rw [fillCost,ite_eq_right empty]
  refine (fillStart pos pc sp bp size).bind
    (m := blockCost 63 * ((n-1)/64) + blockCost ((n-1)%64)) fun t ht => ?_
  exact (Cert.iterate (cost := blockCost 63) (limit := (n-1)/64) (full x n)
    (fun hb h => fillMore hb hn h) (i := 0) _ (Nat.zero_add _) ht).bind
    fun _ h => fillLast pos hn h

structure Generated (x : View) (n : Nat) (y : View) : Prop where
  pc : y.pc = 0x206ce1
  sp : y.regs[4] = 0x123fea0
  size : y.regs[3] = bump n
  proc : y.regs[15] = x.regs[15]
  user : y.regs[6] = memLoad x.ram 0x123fee0 64
  counter : memLoad y.ram 0x629960 64 = 0
  zero : Bytes y.ram 0x123fea0 64 (fun _ => 0)
  frame : Frame (outsideGenerator n) x.ram y.ram

theorem keyBlock (hn : n ≤ 4096) (h : Filled x n y) : Cert 1569 y (Generated x n) := by
  refine (invokeKey h.pc h.sp h.bp).bind (m := 1564) fun _ call => ?_
  refine (chacha20Block call.call).bind (m := 110) fun _ block => ?_
  apply (scrub h.bp (call.afterBlock block)).weaken
  intro u hu
  refine ⟨hu.pc,hu.sp,hu.size.trans h.size,hu.proc.trans h.proc,?_,hu.counter,hu.zero,?_⟩
  · rw [hu.user,h.frame.load]
    refine ⟨by decide,by decide,?_⟩
    intro p lo up
    change 0x123fee0 ≤ p.toNat at lo
    change p.toNat < 0x123fee8 at up
    unfold outsideData outsideCall outsideScratch outsideBuffer Window
    omega
  · refine (h.frame.mono ?_).trans (hu.frame.mono fun _ hp => ⟨hp.1,hp.2.1⟩)
    intro p hp
    refine ⟨⟨hp.1,?_⟩,hp.2.2⟩
    have outside := hp.2.1
    unfold Rng.OutsideState Window at *
    omega

theorem generate (pc : x.pc = fillPc n) (sp : x.regs[4] = 0x123fea0)
    (bp : x.regs[5] = 0x123ff10) (size : x.regs[3] = bump n) (hn : n ≤ 4096) :
    Cert (fillCost n + 1569) x (Generated x n) :=
  (fill pc sp bp size hn).bind fun _ f => keyBlock hn f

end Kernel.Proofs.Direct.RandomRun
