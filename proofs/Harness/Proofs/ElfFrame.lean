import Harness.Proofs.ElfStep
import Harness.Proofs.ElfRead
import Harness.Proofs.ElfValidateOps
import Harness.Proofs.ElfLoadOps
import Harness.Proofs.ImageOps

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.Low.ElfExec
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open _root_.JobChannel.HTTPS.Agent.Low.Sched (R D M field area Trail Slot)
open _root_.JobChannel.HTTPS.Agent.Low.Channel
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add)

variable {root ret sp p q a x w : Word} {r : KernelRun} {k l u n : Nat} {s : Slot}

open _root_.JobChannel.HTTPS.Agent.Low.Direct (virtualAt stackBelow)
open Transfer (userByte homeOf userAt)
open Startup.Window (Span Present)
variable {m m' : Ram} {src dst buf hub off info : Word} {i j t depth : Nat}
variable {A B : Nat → Prop} {P : Word → Prop}

def saves (r : KernelRun) (k : Nat) (ret : Word) :=
  [R r k 3, R r k 12, R r k 13, R r k 14, R r k 15, R r k 5, ret]

def bodyScope (sp info : Word) (s : Slot) : Scope := ⟨sp - 48,info,s⟩

def InfoFree (sp info : Word) :=
  info.toNat + 20 ≤ 0x20d210 ∨
  (0x629940 ≤ info.toNat ∧ info.toNat + 20 ≤ 0x1200000) ∨ sp.toNat + 8 ≤ info.toNat

variable {ph : Phase} {c : Scope} {entry : Nat} {pad : Word}

theorem widenStack (ph : Phase) (s : Slot) (info : Word) {a b : Word}
    (le : a.toNat ≤ b.toNat) : ∀ y, ph.mask ⟨a,info,s⟩ y → ph.mask ⟨b,info,s⟩ y := by
  have stk (y : Nat) (h : Sched.localStack a y) : Sched.localStack b y :=
    ⟨h.1,Nat.lt_of_lt_of_le h.2 le⟩
  intro y h
  cases ph
  · exact Or.imp_left (stk _) h
  · exact Or.imp_left (stk _) h
  · exact Or.imp_left (Or.imp_left (stk _)) h

theorem savedFrame (tr : Trail r k l (ph.mask (bodyScope sp info s)))
    (free : ph = .validate → InfoFree sp info)
    (live : Words (M r k) (sp-48) (saves r entry ret)) :
    Words (M r l) (sp-48) (saves r entry ret) := by
  have top := live.first.lo
  have hi := live.first.hi
  have sub : (sp-48).toNat + 48 = sp.toNat := by
    have eq : (sp-48 + 48).toNat = (sp-48).toNat + 48 := by
      rw [BitVec.toNat_add,show (48 : Word).toNat = 48 from rfl,Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.sub_add_cancel] at eq
    exact eq.symm
  have off (y : Nat) (lo : (sp-48).toNat ≤ y) (lt : y < sp.toNat+8) (low : y < 0x1600000) :
      ¬ ph.mask (bodyScope sp info s) y := by
    have layout := layoutData s
    have sn := s.isLt
    cases ph
    · have safe := free rfl
      change ¬ validateChanges (sp-48) info y
      unfold InfoFree at safe
      unfold validateChanges Sched.localStack area
      omega
    · change ¬ loadChanges s (sp-48) y
      unfold loadChanges Sched.localStack pageChanges leaves userBytes procBytes area
      omega
    · change ¬ commitChanges s (sp-48) y
      unfold commitChanges loadChanges Sched.localStack pageChanges leaves userBytes procBytes
        resetChanges area
      unfold procBytes
      omega
  have move (a : Word) (v : Word) (lo : (sp-48).toNat ≤ a.toNat) (lt : a.toNat ≤ sp.toNat)
      (h : Contains (M r k) a v) : Contains (M r l) a v := by
    have := h.hi
    refine ⟨⟨h.lo,h.hi,?_⟩,(tr.read a 64 h.hi ?_).trans h.value⟩
    · intro i il
      have := small_add (a := a) (i := i) (by omega)
      rw [tr.frame _ (.inl (by omega)) (off _ (by omega) (by omega) (by omega))]
      exact h.live i il
    · intro y hy
      unfold area at hy
      exact off _ (by omega) (by omega) (by omega)
  have plus (a : Word) (b : Nat) (lt : b ≤ 48) (e : a.toNat = (sp-48).toNat + b) :
      (a + 8).toNat = (sp-48).toNat + (b+8) := by
    rw [BitVec.toNat_add,show (8 : Word).toNat = 8 from rfl,Nat.mod_eq_of_lt (by omega)]
    omega
  have e0 : (sp-48).toNat = (sp-48).toNat + 0 := rfl
  have e1 := plus _ 0 (by decide) e0
  have e2 := plus _ 8 (by decide) e1
  have e3 := plus _ 16 (by decide) e2
  have e4 := plus _ 24 (by decide) e3
  have e5 := plus _ 32 (by decide) e4
  have e6 := plus _ 40 (by decide) e5
  exact ⟨move _ _ (by omega) (by omega) live.1,
    move _ _ (by omega) (by omega) live.2.1,
    move _ _ (by omega) (by omega) live.2.2.1,
    move _ _ (by omega) (by omega) live.2.2.2.1,
    move _ _ (by omega) (by omega) live.2.2.2.2.1,
    move _ _ (by omega) (by omega) live.2.2.2.2.2.1,
    move _ _ (by omega) (by omega) live.2.2.2.2.2.2.1,True.intro⟩

structure Prologue (r : KernelRun) (k : Nat) (root ret pc pad : Word) : Prop where
  dest : Reached r (k+8) root pc
  flow : Flow r k (k+8) (StackPart (R r k 4))
  words : Words (M r (k+8)) (R r k 4 - 48) (saves r k ret)
  ptr : R r (k+8) 4 = R r k 4 - 48 - pad
  le : (R r k 4 - 48).toNat ≤ (R r k 4).toNat
  regs : ∀ j, j ≠ 4 → j ≠ 5 → R r (k+8) j = R r k j
  base : R r (k+8) 5 = R r k 4 - 48 + 40

theorem reserveFrame (o : Ordinary r) (h : Reached r k root p) (d : BitVec 8)
    (sl : Slice p (0x48 :: 0x83 :: 0xec :: immBytes 8 d)) :
    Changed r k root (p+4) 4 (R r k 4 - d.signExtend 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,edge,e⟩ := plain h (p+4)
    (sub_r64_imm8_effect_step p 0x48 0xec d (by decide) rfl rfl)
    (sub_r64_imm8_effect_exact p 0x48 0xec d (by decide) rfl rfl)
    h.pc sl rfl rfl
  exact Fetched.change edge o e.writes fun j ne => e.agrees.agree (.reg j)
    (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

theorem rebaseChanged {j : BitVec 5} (h : Changed r k root p j w) (eq : p = q) :
    Changed r k root q j w := eq ▸ h

theorem enterSix (o : Ordinary r) (a : Entering r k root p ret 6)
    (d : BitVec 8) (b0 : Slice p [0x55]) (b1 : Slice (p+1) [0x48,0x89,0xe5])
    (b2 : Slice (p+4) [0x41,0x57]) (b3 : Slice (p+6) [0x41,0x56])
    (b4 : Slice (p+8) [0x41,0x55]) (b5 : Slice (p+10) [0x41,0x54])
    (b6 : Slice (p+12) [0x53]) (b7 : Slice (p+13) (0x48 :: 0x83 :: 0xec :: immBytes 8 d)) :
    Prologue r k root ret (p+17) (d.signExtend 64) := by
  have s0 := a.stack
  have h0 : Pushed r k root (p+1) (reg (stage r k) 4-8) (reg (stage r k) 5) :=
    push o a.dest rfl s0.free.fst 0x55 (by unfold PushOpcode; decide) b0
  have s1 := s0.push h0
  have h1 : Changed r (k+1) root (p+4) 5 (reg (stage r (k+1)) 4) :=
    rebaseChanged (mov64RRStep o h0.dest 0x48 0xe5 (by decide) rfl b1)
      (by rw [BitVec.add_assoc]; rfl)
  have s2 := s1.still h1.still (h1.other 4 (by decide))
  have h2 : Pushed r (k+2) root ((p+4)+2) (reg (stage r (k+2)) 4-8)
      (reg (stage r (k+2)) 15) :=
    pushHi o h1.dest rfl s2.free.fst 0x57 (by unfold PushOpcode; decide) b2
  have s3 := s2.push h2
  rw [h1.other 15 (by decide), h0.regs 15 (by decide)] at s3
  have h3 : Pushed r (k+3) root ((p+6)+2) (reg (stage r (k+3)) 4-8)
      (reg (stage r (k+3)) 14) :=
    pushHi o (Transfer.rebase h2.dest (by rw [BitVec.add_assoc]; rfl) : Reached r (k+3) root (p+6)) rfl s3.free.fst 0x56 (by unfold PushOpcode; decide) b3
  have s4 := s3.push h3
  rw [h2.regs 14 (by decide), h1.other 14 (by decide), h0.regs 14 (by decide)] at s4
  have h4 : Pushed r (k+4) root ((p+8)+2) (reg (stage r (k+4)) 4-8)
      (reg (stage r (k+4)) 13) :=
    pushHi o (Transfer.rebase h3.dest (by rw [BitVec.add_assoc]; rfl) : Reached r (k+4) root (p+8)) rfl s4.free.fst 0x55 (by unfold PushOpcode; decide) b4
  have s5 := s4.push h4
  rw [h3.regs 13 (by decide), h2.regs 13 (by decide), h1.other 13 (by decide), h0.regs 13 (by decide)] at s5
  have h5 : Pushed r (k+5) root ((p+10)+2) (reg (stage r (k+5)) 4-8)
      (reg (stage r (k+5)) 12) :=
    pushHi o (Transfer.rebase h4.dest (by rw [BitVec.add_assoc]; rfl) : Reached r (k+5) root (p+10)) rfl s5.free.fst 0x54 (by unfold PushOpcode; decide) b5
  have s6 := s5.push h5
  rw [h4.regs 12 (by decide), h3.regs 12 (by decide), h2.regs 12 (by decide), h1.other 12 (by decide), h0.regs 12 (by decide)] at s6
  have h6 : Pushed r (k+6) root ((p+12)+1) (reg (stage r (k+6)) 4-8)
      (reg (stage r (k+6)) 3) :=
    push o (Transfer.rebase h5.dest (by rw [BitVec.add_assoc]; rfl) : Reached r (k+6) root (p+12)) rfl s6.free.fst 0x53 (by unfold PushOpcode; decide) b6
  have s7 := s6.push h6
  rw [h5.regs 3 (by decide), h4.regs 3 (by decide), h3.regs 3 (by decide), h2.regs 3 (by decide), h1.other 3 (by decide), h0.regs 3 (by decide)] at s7
  have h7 := reserveFrame o (Transfer.rebase h6.dest (by rw [BitVec.add_assoc]; rfl) :
    Reached r (k+7) root (p+13)) d b7
  obtain ⟨p0,le1⟩ := Transfer.pushAt (sp := reg (stage r k) 4) h0 (Nat.le_refl _)
  obtain ⟨p2,b3⟩ := Transfer.pushAt h2 (by rw [h1.other 4 (by decide)]; exact le1 :
    (reg (stage r (k+2)) 4).toNat ≤ (reg (stage r k) 4).toNat)
  obtain ⟨p3,b4⟩ := Transfer.pushAt h3 b3
  obtain ⟨p4,b5⟩ := Transfer.pushAt h4 b4
  obtain ⟨p5,b6⟩ := Transfer.pushAt h5 b5
  obtain ⟨p6,le7⟩ := Transfer.pushAt h6 b6
  have front : Flow r k (k+8) (StackPart (reg (stage r k) 4)) :=
    ((p0.trans (.plain h1.still)).trans (p2.trans p3)).trans
      ((p4.trans p5).trans (p6.trans (.plain h7.still)))
  have pos : reg (stage r (k+7)) 4 = reg (stage r k) 4 - 48 := by
    rw [h6.ptr,h5.ptr,h4.ptr,h3.ptr,h2.ptr,h1.other 4 (by decide),h0.ptr]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (reg (stage r k) 4 + ·) (by decide)
  refine ⟨Transfer.rebase h7.dest (by rw [BitVec.add_assoc]; rfl),front,?_,?_,?_,?_,?_⟩
  · rw [←pos]
    exact s7.words.above (.plain h7.below)
  · exact h7.val.trans (congrArg (· - d.signExtend 64) pos)
  · rw [←pos]; exact le7
  · intro j sp bp
    unfold Sched.R
    rw [h7.other j sp,h6.regs j sp,h5.regs j sp,h4.regs j sp,h3.regs j sp,h2.regs j sp,
        h1.other j bp,h0.regs j sp]
  · unfold Sched.R
    rw [h7.other 5 (by decide),h6.regs 5 (by decide),h5.regs 5 (by decide),h4.regs 5 (by decide),
        h3.regs 5 (by decide),h2.regs 5 (by decide),h1.val,h0.ptr]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl

theorem leaveSix (o : Ordinary r) (h : Reached r k root p)
    (d : BitVec 8) (pos : R r k 4 = R r entry 4 - 48 - d.signExtend 64)
    (cells : Words (M r k) (R r entry 4-48) (saves r entry ret)) (low : ret.toNat < 2^32)
    (b0 : Slice p (0x48 :: 0x83 :: 0xc4 :: immBytes 8 d)) (b1 : Slice (p+4) [0x5b])
    (b2 : Slice (p+5) [0x41,0x5c]) (b3 : Slice (p+7) [0x41,0x5d])
    (b4 : Slice (p+9) [0x41,0x5e]) (b5 : Slice (p+11) [0x41,0x5f])
    (b6 : Slice (p+13) [0x5d]) (b7 : Slice (p+14) [0xc3]) :
    Unwound r entry k (k+8) root ret (reg (stage r k) 0) := by
  have h0 : Changed r k root (p+4) 4 (reg (stage r k) 4 + d.signExtend 64) :=
    Trap.add64Imm8Step o h 0x48 0xc4 d (by decide) rfl rfl b0
  have sp0 : reg (stage r (k+1)) 4 = reg (stage r entry) 4 - 48 := by
    unfold Sched.R at pos
    rw [h0.val,pos,BitVec.sub_add_cancel]
  have w1 := cells.above (.plain h0.below)
  have h1 : Popped r (k+1) root ((p+4)+1) (reg (stage r entry) 4-48) 3 (reg (stage r entry) 3) :=
    pop o h0.dest sp0 w1.first 0x5b (by unfold PopOpcode; decide) (by decide) b1
  have w2 := w1.shift h1.below
  have h2 : Popped r (k+2) root ((p+5)+2) (reg (stage r entry) 4-48+8) 12 (reg (stage r entry) 12) :=
    popHi o (Transfer.rebase h1.dest (by rw [BitVec.add_assoc]; rfl) : Reached r (k+2) root (p+5)) h1.ptr w2.first 0x5c (by unfold PopOpcode; decide) (by decide) b2
  have w3 := w2.shift h2.below
  have h3 : Popped r (k+3) root ((p+7)+2) (reg (stage r entry) 4-48+8+8) 13 (reg (stage r entry) 13) :=
    popHi o (Transfer.rebase h2.dest (by rw [BitVec.add_assoc]; rfl) : Reached r (k+3) root (p+7)) h2.ptr w3.first 0x5d (by unfold PopOpcode; decide) (by decide) b3
  have w4 := w3.shift h3.below
  have h4 : Popped r (k+4) root ((p+9)+2) (reg (stage r entry) 4-48+8+8+8) 14 (reg (stage r entry) 14) :=
    popHi o (Transfer.rebase h3.dest (by rw [BitVec.add_assoc]; rfl) : Reached r (k+4) root (p+9)) h3.ptr w4.first 0x5e (by unfold PopOpcode; decide) (by decide) b4
  have w5 := w4.shift h4.below
  have h5 : Popped r (k+5) root ((p+11)+2) (reg (stage r entry) 4-48+8+8+8+8) 15 (reg (stage r entry) 15) :=
    popHi o (Transfer.rebase h4.dest (by rw [BitVec.add_assoc]; rfl) : Reached r (k+5) root (p+11)) h4.ptr w5.first 0x5f (by unfold PopOpcode; decide) (by decide) b5
  have w6 := w5.shift h5.below
  have h6 : Popped r (k+6) root ((p+13)+1) (reg (stage r entry) 4-48+8+8+8+8+8) 5 (reg (stage r entry) 5) :=
    pop o (Transfer.rebase h5.dest (by rw [BitVec.add_assoc]; rfl) : Reached r (k+6) root (p+13)) h5.ptr w6.first 0x5d (by unfold PopOpcode; decide) (by decide) b6
  have w7 := w6.shift h6.below
  have retStep := leave o (Transfer.rebase h6.dest (by rw [BitVec.add_assoc]; rfl) :
    Reached r (k+7) root (p+14)) h6.ptr w7.first low b7
  refine ⟨(((((((h0.still.trans h1.still).trans h2.still).trans h3.still).trans h4.still).trans h5.still).trans h6.still).trans retStep.still),retStep.dest,?_,?_,?_⟩
  · rw [retStep.val]
    change reg (stage r entry) 4 - 48 + 8 + 8 + 8 + 8 + 8 + 8 + 8 = _
    rw [BitVec.sub_eq_add_neg]
    simp only [BitVec.add_assoc]
    exact congrArg (reg (stage r entry) 4 + ·) (by decide)
  · rw [retStep.other 0 (by decide),
      h6.regs 0 (by decide) (by decide),
      h5.regs 0 (by decide) (by decide),
      h4.regs 0 (by decide) (by decide),
      h3.regs 0 (by decide) (by decide),
      h2.regs 0 (by decide) (by decide),
      h1.regs 0 (by decide) (by decide),
      h0.other 0 (by decide)]
  · intro j good ne
    have split : ∀ j : BitVec 5, callee j → j ≠ 4 →
        j = 3 ∨ j = 5 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by decide +kernel
    rcases split j good ne with rfl|rfl|rfl|rfl|rfl|rfl
    · rw [retStep.other 3 (by decide),
        h6.regs 3 (by decide) (by decide),
        h5.regs 3 (by decide) (by decide),
        h4.regs 3 (by decide) (by decide),
        h3.regs 3 (by decide) (by decide),
        h2.regs 3 (by decide) (by decide),
        h1.val]
    · rw [retStep.other 5 (by decide),
        h6.val]
    · rw [retStep.other 12 (by decide),
        h6.regs 12 (by decide) (by decide),
        h5.regs 12 (by decide) (by decide),
        h4.regs 12 (by decide) (by decide),
        h3.regs 12 (by decide) (by decide),
        h2.val]
    · rw [retStep.other 13 (by decide),
        h6.regs 13 (by decide) (by decide),
        h5.regs 13 (by decide) (by decide),
        h4.regs 13 (by decide) (by decide),
        h3.val]
    · rw [retStep.other 14 (by decide),
        h6.regs 14 (by decide) (by decide),
        h5.regs 14 (by decide) (by decide),
        h4.val]
    · rw [retStep.other 15 (by decide),
        h6.regs 15 (by decide) (by decide),
        h5.val]

end JobChannel.HTTPS.Agent.Low.ElfExec
