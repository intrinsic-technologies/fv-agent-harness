import Harness.Proofs.RamfsStringStep
import Harness.Proofs.PipeEpilogue
import Harness.Proofs.HybridRows

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
namespace RamfsPath
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open Code
variable {r : KernelRun} {k l : Nat} {root ret sp p q a : Word} {P : Word → Prop}

namespace StringCopy
variable {who : Fin 16} {src dst : Word} {i n : Nat}

private theorem pushAt {w : Word} (h : Pushed r k root q (reg (stage r k) 4 - 8) w)
    (top : (reg (stage r k) 4).toNat ≤ sp.toNat) :
    Flow r k (k+1) (StackPart sp) ∧ (reg (stage r (k+1)) 4).toNat ≤ sp.toNat := by
  have eq := under h.entry
  exact ⟨Flow.push h (by omega),by rw [h.ptr]; omega⟩

private theorem setBase (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x48,0x89,0xe5]) :
    Changed r k root (p+3) 5 (reg (stage r k) 4) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (mov_r64_r64_effect_step p 0x48 0xe5 (by decide) rfl)
    (mov_r64_r64_effect_exact p 0x48 0xe5 (by decide) rfl)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

private structure StrSaved (r : KernelRun) (k l : Nat) (root ret : Word) : Prop where
  dest : Reached r l root 0x205dbd
  flow : Flow r k l (StackPart (reg (stage r k) 4))
  stack : Stack r l 3 (readStack r k ret).tail
  pos : reg (stage r l) 4 = reg (stage r k) 4 - 48
  bp : reg (stage r l) 5 = reg (stage r k) 4 - 8
  regs : ∀ j, j ≠ 4 → j ≠ 5 → reg (stage r l) j = reg (stage r k) j

private theorem saveChars (o : Ordinary r) (a : Entering r k root (0x205db0) ret 9) :
    StrSaved r k (k+7) root ret := by
  have s0 := a.stack
  have h0 : Pushed r k root (0x205db0 + 1) (reg (stage r k) 4 - 8)
      (reg (stage r k) 5) :=
    push o a.dest rfl s0.free.fst 0x55
      (by unfold PushOpcode; decide) b205db0
  have s1 := s0.push h0
  have h1 := setBase o (p := 0x205db1) h0.dest b205db1
  have s2 := s1.still h1.still (h1.other 4 (by decide))
  have h2 : Pushed r (k+2) root (0x205db4 + 2) (reg (stage r (k+2)) 4 - 8)
      (reg (stage r (k+2)) 15) :=
    pushHi o (p := 0x205db4) h1.dest rfl s2.free.fst 0x57
      (by unfold PushOpcode; decide) b205db4
  have s3 := s2.push h2
  rw [h1.other 15 (by decide),
      h0.regs 15 (by decide)] at s3
  have h3 : Pushed r (k+3) root (0x205db6 + 2) (reg (stage r (k+3)) 4 - 8)
      (reg (stage r (k+3)) 14) :=
    pushHi o (p := 0x205db6) h2.dest rfl s3.free.fst 0x56
      (by unfold PushOpcode; decide) b205db6
  have s4 := s3.push h3
  rw [h2.regs 14 (by decide),
      h1.other 14 (by decide),
      h0.regs 14 (by decide)] at s4
  have h4 : Pushed r (k+4) root (0x205db8 + 2) (reg (stage r (k+4)) 4 - 8)
      (reg (stage r (k+4)) 13) :=
    pushHi o (p := 0x205db8) h3.dest rfl s4.free.fst 0x55
      (by unfold PushOpcode; decide) b205db8
  have s5 := s4.push h4
  rw [h3.regs 13 (by decide),
      h2.regs 13 (by decide),
      h1.other 13 (by decide),
      h0.regs 13 (by decide)] at s5
  have h5 : Pushed r (k+5) root (0x205dba + 2) (reg (stage r (k+5)) 4 - 8)
      (reg (stage r (k+5)) 12) :=
    pushHi o (p := 0x205dba) h4.dest rfl s5.free.fst 0x54
      (by unfold PushOpcode; decide) b205dba
  have s6 := s5.push h5
  rw [h4.regs 12 (by decide),
      h3.regs 12 (by decide),
      h2.regs 12 (by decide),
      h1.other 12 (by decide),
      h0.regs 12 (by decide)] at s6
  have h6 : Pushed r (k+6) root (0x205dbc + 1) (reg (stage r (k+6)) 4 - 8)
      (reg (stage r (k+6)) 3) :=
    push o (p := 0x205dbc) h5.dest rfl s6.free.fst 0x53
      (by unfold PushOpcode; decide) b205dbc
  have s7 := s6.push h6
  rw [h5.regs 3 (by decide),
      h4.regs 3 (by decide),
      h3.regs 3 (by decide),
      h2.regs 3 (by decide),
      h1.other 3 (by decide),
      h0.regs 3 (by decide)] at s7

  obtain ⟨p0,b1⟩ := pushAt (sp := reg (stage r k) 4) h0 (Nat.le_refl _)
  obtain ⟨p2,b3⟩ := pushAt h2 (by rw [h1.other 4 (by decide)]; exact b1 :
    (reg (stage r (k+2)) 4).toNat ≤ (reg (stage r k) 4).toNat)
  obtain ⟨p3,b4⟩ := pushAt h3 b3
  obtain ⟨p4,b5⟩ := pushAt h4 b4
  obtain ⟨p5,b6⟩ := pushAt h5 b5
  have p6 := (pushAt h6 b6).1
  have front : Flow r k (k+7) (StackPart (reg (stage r k) 4)) :=
    ((p0.trans (.plain h1.still)).trans (p2.trans p3)).trans
      ((p4.trans p5).trans p6)
  have pos : reg (stage r (k+7)) 4 = reg (stage r k) 4 - 48 := by
    rw [h6.ptr,h5.ptr,h4.ptr,h3.ptr,h2.ptr,h1.other 4 (by decide),h0.ptr]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (reg (stage r k) 4 + ·) (by decide)
  refine ⟨h6.dest,front,s7,pos,?_,?_⟩
  · rw [h6.regs 5 (by decide),h5.regs 5 (by decide),h4.regs 5 (by decide),
        h3.regs 5 (by decide),h2.regs 5 (by decide),h1.val,h0.ptr]
  · intro j hj hb
    rw [h6.regs j hj,h5.regs j hj,h4.regs j hj,h3.regs j hj,h2.regs j hj,
        h1.other j hb,h0.regs j hj]

variable {entry : Nat}

private theorem restoreChars (o : Ordinary r) (h : Reached r k root 0x205e68)
    (pos : reg (stage r k) 4 = reg (stage r entry) 4 - 48)
    (cells : Words (r.state k).cpu.external (reg (stage r k) 4) (readStack r entry ret).tail)
    (low : ret.toNat < 2^32) :
    Unwound r entry k (k+7) root ret (reg (stage r k) 0) := by
  have w1 := cells
  simp only [readStack,List.tail_cons] at w1
  have h1 : Popped r k root (0x205e68 + 1) (reg (stage r k) 4) 3 (reg (stage r entry) 3) :=
    pop o (p := 0x205e68) h rfl w1.first 0x5b (by unfold PopOpcode; decide) (by decide)
      b205e68
  have w2 := w1.shift h1.below
  have h2 : Popped r (k+1) root (0x205e69 + 2) (reg (stage r k) 4+8) 12 (reg (stage r entry) 12) :=
    popHi o (p := 0x205e69) h1.dest h1.ptr w2.first 0x5c (by unfold PopOpcode; decide) (by decide)
      b205e69
  have w3 := w2.shift h2.below
  have h3 : Popped r (k+2) root (0x205e6b + 2) (reg (stage r k) 4+8+8) 13 (reg (stage r entry) 13) :=
    popHi o (p := 0x205e6b) h2.dest h2.ptr w3.first 0x5d (by unfold PopOpcode; decide) (by decide)
      b205e6b
  have w4 := w3.shift h3.below
  have h4 : Popped r (k+3) root (0x205e6d + 2) (reg (stage r k) 4+8+8+8) 14 (reg (stage r entry) 14) :=
    popHi o (p := 0x205e6d) h3.dest h3.ptr w4.first 0x5e (by unfold PopOpcode; decide) (by decide)
      b205e6d
  have w5 := w4.shift h4.below
  have h5 : Popped r (k+4) root (0x205e6f + 2) (reg (stage r k) 4+8+8+8+8) 15 (reg (stage r entry) 15) :=
    popHi o (p := 0x205e6f) h4.dest h4.ptr w5.first 0x5f (by unfold PopOpcode; decide) (by decide)
      b205e6f
  have w6 := w5.shift h5.below
  have h6 : Popped r (k+5) root (0x205e71 + 1) (reg (stage r k) 4+8+8+8+8+8) 5 (reg (stage r entry) 5) :=
    pop o (p := 0x205e71) h5.dest h5.ptr w6.first 0x5d (by unfold PopOpcode; decide) (by decide)
      b205e71
  have w7 := w6.shift h6.below
  have retStep := leave o (p := 0x205e72) h6.dest h6.ptr w7.first low
    b205e72
  refine ⟨((((((h1.still.trans h2.still).trans h3.still).trans h4.still).trans h5.still).trans h6.still).trans retStep.still),retStep.dest,?_,?_,?_⟩
  · rw [retStep.val,pos]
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
      h1.regs 0 (by decide) (by decide)]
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

def localSp (sp : Word) := sp - 48 - 8

structure Frame (r : KernelRun) (entry k : Nat) (ret sp dst : Word) : Prop where
  original : reg (stage r entry) 4 = sp
  bound : (sp-48).toNat ≤ sp.toNat
  words : Words (r.state k).cpu.external (sp-48) (readStack r entry ret).tail
  localCell : Contains (r.state k).cpu.external (localSp sp) dst
  room : Space (r.state k).cpu.external (localSp sp) 2

structure Prepared (r : KernelRun) (entry k : Nat) (root ret sp : Word)
    (who : Fin 16) (src dst : Word) (n : Nat) : Prop where
  frame : Frame r entry k ret sp dst
  flow : Flow r entry k (StackPart sp)
  ptr : reg (stage r k) 4 = localSp sp
  path : (n = 0 ∧ Reached r k root 0x205e64 ∧ reg (stage r k) 0 = einval) ∨
    (0 < n ∧ Reached r k root 0x205df0 ∧ Cursor r k (localSp sp) who src n 0)

private theorem setup (o : Ordinary r) (h : Reached r k root 0x205dbd)
    (map : Direct.Mapped r k root) (top : Cell (r.state k).cpu.external sp)
    (room : Space (r.state k).cpu.external sp 3)
    (ptr : reg (stage r k) 4 = sp)
    (bp : reg (stage r k) 5 + 0xffffffffffffffd0 = sp-8)
    (di : reg (stage r k) 7 = Roles.procAddr who) (dx : reg (stage r k) 2 = src)
    (si : reg (stage r k) 6 = dst) (cx : reg (stage r k) 1 = num n) (lim : n < 2^64) :
    ∃ l, Flow r k l (StackPart sp) ∧ reg (stage r l) 4 = sp - 8 ∧
      Contains (r.state l).cpu.external (sp-8) dst ∧
      ((n = 0 ∧ Reached r l root 0x205e64 ∧ reg (stage r l) 0 = einval) ∨
        (0 < n ∧ Reached r l root 0x205df0 ∧ Cursor r l (sp-8) who src n 0)) := by
  have hi := top.hi
  have z := startPath (P := StackPart sp) h map (fun _ b => by have := b.2; omega)
  have a := z.next o i205dbd rfl (by
    constructor
    · change Cell (r.state k).cpu.external (reg (stage r k) 4 - 8)
      rw [ptr]; exact room.fst
    · change ∀ j < 8, StackPart sp (reg (stage r k) 4 - 8 + BitVec.ofNat 64 j)
      rw [ptr]; exact covers room.fst)
  have b := a.next o i205dbe rfl (by
    change WritableBytes _ (reg (stage r k) 5 + 0xffffffffffffffd0) 8 (StackPart sp)
    rw [bp]
    have cv := (a.flow.cell room.fst)
    have cl : Cell (memStore (r.state k).cpu.external (reg (stage r k) 4 - 8)
        (reg (stage r k) 0)) (sp-8) := by
      refine ⟨cv.lo,cv.hi,?_⟩
      intro j hj
      exact memStore_isSome _ _ _ _ (room.fst.live j hj)
    exact ⟨cl.writable.toBacked,cl.hi,covers cl⟩)
  have c := b.next o i205dc2 rfl trivial
  have d := c.next o i205dc9 rfl trivial
  have e := d.next o i205dcc rfl rfl
  have saved : memLoad (memStore
      (memStore (r.state k).cpu.external (reg (stage r k) 4 - 8) (reg (stage r k) 0))
      (reg (stage r k) 5 + 0xffffffffffffffd0) (reg (stage r k) 6)) (sp-8) 64 = dst := by
    rw [bp,si]; exact memLoad_memStore _ _ (by decide) (by decide) _
  have zero : ((reg (stage r k) 1 &&& reg (stage r k) 1) == 0) = decide (n = 0) := by
    rw [BitVec.and_self,cx,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq,←BitVec.toNat_inj,numVal lim]
    rfl
  by_cases empty : n = 0
  · refine ⟨_,e.flow,(e.model.regs 4).trans (congrArg (· - 8) ptr),
      ⟨e.flow.cell room.fst,(e.read _ 64 room.fst.hi).trans saved⟩,
      .inl ⟨empty,e.dest ?_,e.model.regs 0⟩⟩
    change (if (reg (stage r k) 1 &&& reg (stage r k) 1) == 0 then (0x205e64 : Word)
      else 0x205dd2) = 0x205e64
    rw [zero,decide_eq_true empty]; rfl
  have f := e.next o i205dd2 (by
    change (if (reg (stage r k) 1 &&& reg (stage r k) 1) == 0 then (0x205e64 : Word)
      else 0x205dd2) = 0x205dd2
    rw [zero,decide_eq_false empty]; rfl) trivial
  have g := f.next o i205dd5 rfl trivial
  have j := g.next o i205dd8 rfl trivial
  have u := j.next o i205ddd rfl trivial
  have v := u.next o i205de0 rfl trivial
  have w := v.next o i205de4 rfl trivial
  have x := w.next o i205deb rfl trivial
  have y := x.next o i205ded rfl trivial
  have pos : reg (stage r (k+13)) 4 = sp-8 := (y.model.regs 4).trans (congrArg (· - 8) ptr)
  refine ⟨_,y.flow,pos,⟨y.flow.cell room.fst,(y.read _ 64 room.fst.hi).trans saved⟩,
    .inr ⟨by omega,y.atPC,⟨pos,?_,?_,?_,(y.model.regs 14).trans cx,(y.model.regs 15).trans dx⟩⟩⟩
  · rw [y.model.regs]; exact bp
  · rw [y.model.regs]
    change (((reg (stage r k) 3).setWidth 32 ^^^ (reg (stage r k) 3).setWidth 32).setWidth 64) = _
    rw [BitVec.xor_self]; rfl
  · rw [y.model.regs]
    change BitVec.setWidth 64
      (BitVec.ofInt 32 ((BitVec.setWidth 32 ((reg (stage r k) 7 - 0x20d210) >>> 4)).toInt *
        (0xb823ee09#32).toInt)) = _
    rw [di]; exact Transfer.recover who

theorem prepare (o : Ordinary r)
    (a : AtCall r k root 0x205db0 ret sp (Roles.procAddr who) dst src (num n))
    (low : ret.toNat < 2^32) (room : Space (r.state k).cpu.external sp 9)
    (map : Direct.Mapped r k root) (lim : n < 2^64) :
    ∃ l, Prepared r k l root ret sp who src dst n := by
  have st : Stack r k 9 [ret] := .start (by rw [a.ptr]; exact room)
    (by rw [a.ptr]; exact ⟨a.cell,a.top⟩)
  have sv := saveChars o ⟨a.dest,st,low⟩
  have pos := sv.pos.trans (congrArg (· - 48) a.ptr)
  have saved := sv.stack
  have free := saved.free
  have words := saved.words
  rw [pos] at free words
  have upper := a.cell.hi
  have front := sv.flow
  rw [a.ptr] at front
  have mapped := front.mapped map (by
    intro x hx h
    have lo : 0x1a00000 ≤ x.toNat := hx.1
    have := h.2
    omega)
  have fixed : reg (stage r (k+7)) 5 + 0xffffffffffffffd0 = sp-48-8 := by
    rw [sv.bp,a.ptr]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  obtain ⟨l,f,ptr,cell,state⟩ := setup o sv.dest mapped words.first.toCell free pos fixed
    ((sv.regs 7 (by decide) (by decide)).trans a.process)
    ((sv.regs 2 (by decide) (by decide)).trans a.fromPtr)
    ((sv.regs 6 (by decide) (by decide)).trans a.toPtr)
    ((sv.regs 1 (by decide) (by decide)).trans a.count) lim
  have bd : (sp-48).toNat ≤ sp.toNat := by
    have lo := a.cell.lo
    rw [BitVec.toNat_sub_of_le (by change 48 ≤ sp.toNat; omega)]
    omega
  refine ⟨l,⟨a.ptr,bd,words.above ?_,cell,free.rest.move (fun _ => f.cell)⟩,
    front.trans (f.allow (fun _ h => ⟨h.1,Nat.lt_of_lt_of_le h.2 bd⟩)),ptr,state⟩
  intro x ge hi
  exact f.frame x (.inl hi) (fun h => Nat.not_lt_of_ge ge h.2)

private theorem discard (o : Ordinary r) (h : Reached r k root 0x205e64) :
    Changed r k root 0x205e68 4 (reg (stage r k) 4 + 8) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h 0x205e68
    (add_r64_imm8_effect_step 0x205e64 0x48 0xc4 8 (by decide) rfl rfl)
    (add_r64_imm8_effect_exact 0x205e64 0x48 0xc4 8 (by decide) rfl rfl)
    h.pc b205e64 rfl rfl
  exact Fetched.change edge o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

theorem Frame.restore (f : Frame r entry k ret sp dst) (o : Ordinary r)
    (h : Reached r l root 0x205e64) (ptr : reg (stage r l) 4 = localSp sp)
    (low : ret.toNat < 2^32)
    (safe : Pipes.Above (r.state l).cpu.external (r.state k).cpu.external (sp-48)) :
    Unwound r entry l (l+8) root ret (reg (stage r l) 0) := by
  have step := discard o h
  have pos : reg (stage r (l+1)) 4 = sp-48 := by rw [step.val,ptr,localSp,BitVec.sub_add_cancel]
  have words := (f.words.above safe).above (Pipes.Above.plain step.still.frame)
  have back := restoreChars o (entry := entry) step.dest (by rw [pos,f.original])
    (by rw [pos]; exact words) low
  exact ⟨step.still.trans back.steps,back.dest,back.ptr,
    back.answer.trans (step.other 0 (by decide)),back.saved⟩

end StringCopy
end RamfsPath
end JobChannel.HTTPS.Agent.Low
