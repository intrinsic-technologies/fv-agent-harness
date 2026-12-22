import Harness.Proofs.CopyFrame

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Pipes
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout X86Proofs
open _root_.JobChannel.Harness Harness.Spec.Runtime
open Low (Word)
variable {d e : Pipe} {j : Journal} {r : KernelRun} {k n i t : Nat} {m m' : Ram}
  {p a x : Word} {v : BitVec n}
open Low (stage Reached reg lo num stride Ordinary)
variable {root q : Word} {l u : Nat} {b : UInt8} {data : Bytes}

open Low.Loop (pc)
variable {len : Nat}

abbrev upper (j : BitVec 5) := j = 12 ∨ j = 13 ∨ j = 15
def Upper (r : KernelRun) (k t : Nat) :=
  ∀ j, upper j → reg (stage r t) j = reg (stage r k) j

theorem Upper.trans (a : Upper r k n) (b : Upper r n l) : Upper r k l :=
  fun j hj => (b j hj).trans (a j hj)

theorem upper_regs : ∀ j : BitVec 5, upper j →
    j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 6 ∧ j ≠ 7 ∧ j ≠ 8 := by decide +kernel

structure SendStart (r : KernelRun) (k n : Nat) (root : Word) (d : Pipe) (len : Nat) : Prop where
  frames : Frames r k n
  live : (record r k n d).lost = none
  space : (slot r k n d).buffer.used + len ≤ chunkMax
  pos : 0 < len
  area : Area (r.state (k+n)).cpu.external d
  dest : Reached r (k+n) root 0x202890
  addr : reg (stage r (k+n)) 0 = base d + 16
  size : reg (stage r (k+n)) 1 = num (slot r k n d).buffer.used
  tail : reg (stage r (k+n)) 2 = num ((current r k n d).head + (slot r k n d).buffer.used)
  count : reg (stage r (k+n)) 3 = num len
  ring : reg (stage r (k+n)) 14 = stride d
  idx : reg (stage r (k+n)) 6 = num 0

def tailIndex (r : KernelRun) (k n : Nat) (d : Pipe) (i : Nat) :=
  (current r k n d).index ((slot r k n d).buffer.used+i)

theorem tailIndex_lt (r : KernelRun) (k n : Nat) (d : Pipe) (i : Nat) :
    tailIndex r k n d i < chunkMax := (current r k n d).in_range _

theorem SendStart.distinct (s : SendStart r k n root d len) (hi : i < len) (lt : l < i) :
    tailIndex r k n d l ≠ tailIndex r k n d i := by
  have room := s.space
  intro same
  unfold tailIndex at same
  have eq := index_injective (currentBounded s.frames s.live) (by omega) (by omega) same
  omega

structure Sending (r : KernelRun) (k n t : Nat) (root : Word) (d : Pipe) (len i : Nat) : Prop where
  wait : Waits r k n t
  area : Area (r.state (k+t)).cpu.external d
  dest : Reached r (k+t) root (pc .send i len)
  addr : reg (stage r (k+t)) 0 = base d + 16
  size : reg (stage r (k+t)) 1 = num (slot r k n d).buffer.used
  tail : reg (stage r (k+t)) 2 = num ((current r k n d).head + (slot r k n d).buffer.used)
  count : reg (stage r (k+t)) 3 = num len
  ring : reg (stage r (k+t)) 14 = stride d
  idx : reg (stage r (k+t)) 6 = num i
  head : (slot r k t d).buffer.head = (slot r k n d).buffer.head
  used : (slot r k t d).buffer.used = (slot r k n d).buffer.used
  source : ∀ l < len, temp r (k+t) l = temp r (k+n) l
  frame : Intact r (k+n) (k+t)
  preserved : Upper r (k+n) (k+t)
  cells : ∀ l < i, (slot r k t d).buffer.atIndex (tailIndex r k n d l) = temp r (k+n) l

theorem SendStart.begin (s : SendStart r k n root d len) : Sending r k n n root d len 0 := by
  refine ⟨.refl s.frames,s.area,?_,s.addr,s.size,s.tail,s.count,s.ring,s.idx,rfl,rfl,
    fun _ _ => rfl,.refl,fun _ _ => rfl,fun _ lt => by omega⟩
  rw [pc,ite_eq_left s.pos]
  exact s.dest

theorem Sending.next (a : Sending r k n t root d len i)
    (o : Ordinary r) (s : SendStart r k n root d len) (hi : i < len) :
    Sending r k n (t+7) root d len (i+1) := by
  have room := s.space
  have cap : len ≤ chunkMax := by omega
  have h := a.dest
  rw [pc,ite_eq_left hi] at h
  have iter : WriteIteration r (k+t) root d i len (tailIndex r k n d i) := by
    unfold tailIndex Ring.index
    rw [←Nat.add_assoc]
    exact writeIteration o h a.area a.ring a.tail a.count a.idx hi cap
  have atIndex : tailIndex r k n d i =
      (current r k t d).index ((slot r k n d).buffer.used+i) := (a.wait.index_eq d _).symm
  have pause := iter.copy.free a.wait.frames _ atIndex (by rw [a.used]; omega) (by omega)
  have loc := tailIndex_lt r k n d i
  have keep : Upper r (k+t) (k+t+7) := by
    intro j hj
    obtain ⟨_,_,_,s6,s7,s8⟩ := upper_regs j hj
    exact iter.other j s6 s7 s8
  refine ⟨a.wait.trans pause, iter.copy.area a.area,iter.dest,
    (iter.other 0 (by decide) (by decide) (by decide)).trans a.addr,
    (iter.other 1 (by decide) (by decide) (by decide)).trans a.size,
    (iter.other 2 (by decide) (by decide) (by decide)).trans a.tail,
    (iter.other 3 (by decide) (by decide) (by decide)).trans a.count,
    (iter.other 14 (by decide) (by decide) (by decide)).trans a.ring,
    iter.val,(iter.copy.head loc).trans a.head,(iter.copy.used loc).trans a.used,?_,
    a.frame.trans ⟨iter.copy.frame,iter.other 4 (by decide) (by decide) (by decide)⟩,a.preserved.trans keep,?_⟩
  · intro l lt
    exact (iter.copy.keepsTemp loc (Nat.lt_of_lt_of_le lt cap)).trans (a.source _ lt)
  · intro l lt
    by_cases e : l = i
    · subst l
      exact (iter.copy.atDest (cellLow d loc)).trans (a.source _ hi)
    have earlier : l < i := by omega
    exact (iter.copy.otherCell loc (tailIndex_lt r k n d l) (s.distinct hi earlier)).trans
      (a.cells l earlier)

theorem SendStart.prefix (s : SendStart r k n root d len) (o : Ordinary r) (hi : i ≤ len) :
    Sending r k n (n+7*i) root d len i := by
  induction i with
  | zero => simpa only [Nat.mul_zero,Nat.add_zero] using s.begin
  | succ i ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact (ih (by omega)).next o s hi

end JobChannel.HTTPS.Agent.Pipes
