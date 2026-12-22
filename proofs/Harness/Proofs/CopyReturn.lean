import Harness.Proofs.CopyLocals

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p q : Word} {r : KernelRun} {bs : List UInt8} {i : Nat}
open Device
variable {k : Nat} {v : BitVec n} {bus : Device.Bus}

open X86Proofs.VM Loop
namespace Transfer
open Startup Startup.Window
variable {u l j pos : Nat} {mem mem' : Ram} {buf : Word}
variable {who : Fin 16} {live : Present}
open _root_.JobChannel.Harness (chunkMax)
open Pipes (Over Static Above)
open JobChannel.HTTPS.Agent.Low.Direct (atOffset atLoop atCheckedPC)
variable {d : Bool} {sp ret hub : Word}
open JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Batch Moved Mapped Place virtualAt stackBelow)
variable {entry : Nat} {src dst : Nat → Word}

open HybridBytes

theorem testRemaining (o : Ordinary r) (h : Reached r k root (atLoop d 0x2059f5)) :
    Retained r k root (atLoop d 0x2059f8) ∧
      cc (stage r (k+1)) 4 = decide (reg (stage r k) 3 = 0) := by
  cases d
  · exact testCount o h b2059f5
  · exact testCount o h b205c25

theorem Cursor.test (cur : Cursor r k root who d buf hub n) (o : Ordinary r) (cap : n ≤ 4096) :
    Block r k 2 root (if n = 0 then atLoop d 0x205a5f else atLoop d 0x2059fa) [] := by
  obtain ⟨a,zero⟩ := testRemaining o cur.here
  have eq : cc (stage r (k+1)) 4 = decide (n = 0) := by
    rw [zero,cur.left,Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
    constructor
    · intro e
      have len := num_small (i := n) (by omega)
      rw [e] at len
      exact len.symm
    · intro e; rw [e]; rfl
  have b := cond8 o a.dest 4 0x65 (decide (n = 0)) eq
    (by cases d; exact b2059f8; exact b205c28) (by cases d <;> decide)
  refine ⟨a.still.trans b.still,rebase b.dest ?_,fun j _ => (b.regs j).trans (a.regs j)⟩
  simp only [decide_eq_true_eq]
  cases d <;> split <;> rfl

theorem popFrame (o : Ordinary r) (h : Reached r k root (atLoop d 0x205a63))
    (pos : reg (stage r k) 4 = reg (stage r entry) 4 - 72)
    (cells : Words (r.state k).cpu.external (reg (stage r k) 4+24) (readStack r entry ret).tail)
    (low : ret.toNat < 2^32) :
    Unwound r entry k (k+8) root ret (reg (stage r k) 0) := by
  have w0 := cells
  simp only [readStack,List.tail_cons] at w0
  have h0 := releaseLocals o h (by cases d; exact b205a63; exact b205c93)
  have w1 := w0.above (.plain h0.below)
  have h1 : Popped r (k+1) root (atLoop d 0x205a67 + 1) (reg (stage r k) 4+24) 3 (reg (stage r entry) 3) :=
    pop o (p := atLoop d 0x205a67) (rebase h0.dest (by cases d <;> rfl)) h0.val w1.first 0x5b (by unfold PopOpcode; decide) (by decide)
      (by cases d; exact b205a67; exact b205c97)
  have w2 := w1.shift h1.below
  have h2 : Popped r (k+2) root (atLoop d 0x205a68 + 2) (reg (stage r k) 4+24+8) 12 (reg (stage r entry) 12) :=
    popHi o (p := atLoop d 0x205a68) (rebase h1.dest (by cases d <;> rfl)) h1.ptr w2.first 0x5c (by unfold PopOpcode; decide) (by decide)
      (by cases d; exact b205a68; exact b205c98)
  have w3 := w2.shift h2.below
  have h3 : Popped r (k+3) root (atLoop d 0x205a6a + 2) (reg (stage r k) 4+24+8+8) 13 (reg (stage r entry) 13) :=
    popHi o (p := atLoop d 0x205a6a) (rebase h2.dest (by cases d <;> rfl)) h2.ptr w3.first 0x5d (by unfold PopOpcode; decide) (by decide)
      (by cases d; exact b205a6a; exact b205c9a)
  have w4 := w3.shift h3.below
  have h4 : Popped r (k+4) root (atLoop d 0x205a6c + 2) (reg (stage r k) 4+24+8+8+8) 14 (reg (stage r entry) 14) :=
    popHi o (p := atLoop d 0x205a6c) (rebase h3.dest (by cases d <;> rfl)) h3.ptr w4.first 0x5e (by unfold PopOpcode; decide) (by decide)
      (by cases d; exact b205a6c; exact b205c9c)
  have w5 := w4.shift h4.below
  have h5 : Popped r (k+5) root (atLoop d 0x205a6e + 2) (reg (stage r k) 4+24+8+8+8+8) 15 (reg (stage r entry) 15) :=
    popHi o (p := atLoop d 0x205a6e) (rebase h4.dest (by cases d <;> rfl)) h4.ptr w5.first 0x5f (by unfold PopOpcode; decide) (by decide)
      (by cases d; exact b205a6e; exact b205c9e)
  have w6 := w5.shift h5.below
  have h6 : Popped r (k+6) root (atLoop d 0x205a70 + 1) (reg (stage r k) 4+24+8+8+8+8+8) 5 (reg (stage r entry) 5) :=
    pop o (p := atLoop d 0x205a70) (rebase h5.dest (by cases d <;> rfl)) h5.ptr w6.first 0x5d (by unfold PopOpcode; decide) (by decide)
      (by cases d; exact b205a70; exact b205ca0)
  have w7 := w6.shift h6.below
  have retStep := leave o (p := atLoop d 0x205a71) (rebase h6.dest (by cases d <;> rfl)) h6.ptr w7.first low
    (by cases d; exact b205a71; exact b205ca1)
  refine ⟨(((((((h0.still.trans h1.still).trans h2.still).trans h3.still).trans h4.still).trans h5.still).trans h6.still).trans retStep.still),retStep.dest,?_,?_,?_⟩
  · rw [retStep.val,pos]
    change reg (stage r entry) 4 - 72 + 24 + 8 + 8 + 8 + 8 + 8 + 8 + 8 = _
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

theorem returnStatus {ans : Word} (o : Ordinary r) (h : Reached r k root (atLoop d 0x205a5f))
    (pos : reg (stage r k) 4 = reg (stage r entry) 4 - 72)
    (bp : reg (stage r k) 5 = reg (stage r k) 4 + 64)
    (status : Contains (r.state k).cpu.external (reg (stage r k) 4+16) ans)
    (cells : Words (r.state k).cpu.external (reg (stage r k) 4+24) (readStack r entry ret).tail)
    (low : ret.toNat < 2^32) :
    Unwound r entry k (k+9) root ret ans := by
  have addr : reg (stage r k) 5 + 0xffffffffffffffd0 = reg (stage r k) 4+16 := by
    rw [bp,BitVec.add_assoc]; rfl
  have z := loadAnswer o h (by cases d; exact b205a5f; exact b205c8f)
    (by rw [addr]; exact status.writable.toBacked)
  have val := z.val
  rw [addr,status.value] at val
  have done := popFrame o (d := d) (rebase z.dest (by cases d <;> rfl))
    ((z.other 4 (by decide)).trans pos) (by rw [z.other 4 (by decide)]; exact cells.above (.plain z.below)) low
  rw [val] at done
  exact done.prepend z.still

theorem finish (o : Ordinary r) (cur : Cursor r k root who d buf hub 0)
    (frame : Frame r entry k who ret) (low : ret.toNat < 2^32) :
    Unwound r entry k (k+11) root ret 0 := by
  have first := cur.test o (by decide)
  simp only [↓reduceIte] at first
  have ptr := first.kept 4 (by simp)
  have bp : reg (stage r (k+2)) 5 = reg (stage r (k+2)) 4 + 64 := by
    rw [first.kept 5 (by simp),ptr,cur.bp]
  have cells := (frame.words.survive (l := k+2) ⟨Above.plain first.still.frame,ptr⟩).cells
  unfold savedWords at cells
  have rest := cells.rest
  rw [BitVec.add_assoc,show (16 : Word)+8 = 24 by decide] at rest
  exact (returnStatus o first.dest (ptr.trans frame.pos) bp cells.first rest low).prepend first.still

theorem emptyProcedure (o : Ordinary r)
    (a : AtCall r k root (atOffset d 0x205970) ret sp (Roles.procAddr who)
      (if d then buf else hub) (if d then hub else buf) (num 0))
    (low : ret.toNat < 2^32) (room : Space (r.state k).cpu.external sp 11) :
    let l := k+32
    Pipes.Back r k l root ret sp ∧ reg (stage r l) 0 = 0 ∧ Flow r k l (StackPart sp) := by
  have stack : Stack r k 11 [ret] := Stack.start (by rw [a.ptr]; exact room)
    (by rw [a.ptr]; exact ⟨a.cell,a.top⟩)
  obtain ⟨front,frame,cur⟩ := enterEmpty (d := d) (buf := buf) (hub := hub) (ret := ret)
    o ⟨a.dest,stack,low⟩ a.process a.toPtr a.fromPtr a.count
  have done := finish o cur frame low
  have flow := front.trans (.plain done.steps)
  dsimp only
  rw [←a.ptr]
  refine ⟨⟨done.dest,done.ptr,done.saved,?_⟩,done.answer,flow⟩
  intro x ge hi
  rw [stepUp stack.words.first.toCell] at ge
  exact flow.frame x (.inl hi) (by unfold StackPart; omega)

end Transfer
end JobChannel.HTTPS.Agent.Low
