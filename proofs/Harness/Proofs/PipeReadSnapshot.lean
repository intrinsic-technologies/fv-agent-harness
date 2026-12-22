import Harness.Proofs.CopyFrame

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

structure ReceiveStart (r : KernelRun) (k n : Nat) (root : Word) (d : Pipe) (len : Nat) : Prop where
  frames : Frames r k n
  live : (record r k n d).lost = none
  ready : len ≤ (slot r k n d).buffer.used
  pos : 0 < len
  area : Area (r.state (k+n)).cpu.external d
  dest : Reached r (k+n) root 0x202610
  first : reg (stage r (k+n)) 0 = num (current r k n d).head
  count : reg (stage r (k+n)) 3 = num len
  ring : reg (stage r (k+n)) 13 = stride d
  idx : reg (stage r (k+n)) 1 = num 0

structure Receiving (r : KernelRun) (k n t : Nat) (root : Word) (d : Pipe) (len i : Nat) : Prop where
  wait : Waits r k n t
  area : Area (r.state (k+t)).cpu.external d
  dest : Reached r (k+t) root (pc .recv i len)
  first : reg (stage r (k+t)) 0 = num (current r k n d).head
  count : reg (stage r (k+t)) 3 = num len
  ring : reg (stage r (k+t)) 13 = stride d
  idx : reg (stage r (k+t)) 1 = num i
  other : ∀ j, j ≠ 1 → j ≠ 2 → reg (stage r (k+t)) j = reg (stage r (k+n)) j
  head : (slot r k t d).buffer.head = (slot r k n d).buffer.head
  used : (slot r k t d).buffer.used = (slot r k n d).buffer.used
  cells : ∀ l < chunkMax, (slot r k t d).buffer.atIndex l = (slot r k n d).buffer.atIndex l
  frame : Shelter r (k+n) (k+t)
  saved : ∀ l < i, temp r (k+t) l = (slot r k n d).buffer.atIndex ((current r k n d).index l)

theorem ReceiveStart.begin (s : ReceiveStart r k n root d len) :
    Receiving r k n n root d len 0 := by
  refine ⟨.refl s.frames,s.area,?_,s.first,s.count,s.ring,s.idx,fun _ _ _ => rfl,
    rfl,rfl,fun _ _ => rfl,.refl,fun _ lt => by omega⟩
  rw [pc,ite_eq_left s.pos]
  exact s.dest

theorem ReceiveStart.cap (s : ReceiveStart r k n root d len) : len ≤ chunkMax :=
  Nat.le_trans s.ready ((s.frames.valid d).1 s.live).2

theorem Receiving.next (a : Receiving r k n t root d len i)
    (o : Ordinary r) (s : ReceiveStart r k n root d len) (hi : i < len) :
    Receiving r k n (t+7) root d len (i+1) := by
  have cap := s.cap
  have lenOK := Nat.lt_of_lt_of_le hi cap
  have h := a.dest
  rw [pc,ite_eq_left hi] at h
  have iter : ReadIteration r (k+t) root d i len ((current r k n d).index i) :=
    readIteration o h a.area a.ring a.first a.count a.idx hi cap
  have pause := iter.copy.privateStep a.wait.frames lenOK
  refine ⟨a.wait.trans pause,iter.copy.area a.area,iter.dest,
    (iter.other 0 (by decide) (by decide)).trans a.first,
    (iter.other 3 (by decide) (by decide)).trans a.count,
    (iter.other 13 (by decide) (by decide)).trans a.ring,iter.val,
    fun j hn he => (iter.other j hn he).trans (a.other j hn he),
    (iter.copy.keepsHead lenOK d).trans a.head,(iter.copy.keepsUsed lenOK d).trans a.used,
    fun l lt => (iter.copy.keepsCell lenOK d lt).trans (a.cells l lt),a.frame.trans iter.copy.frame,?_⟩
  intro l lt
  by_cases eq : l = i
  · subst l
    exact (iter.copy.atDest (scratchLow lenOK)).trans (a.cells _ ((current r k n d).in_range i))
  have earlier : l < i := by omega
  exact (iter.copy.otherTemp lenOK (by omega) eq).trans (a.saved _ earlier)

theorem ReceiveStart.prefix (s : ReceiveStart r k n root d len) (o : Ordinary r) (hi : i ≤ len) :
    Receiving r k n (n+7*i) root d len i := by
  induction i with
  | zero => simpa only [Nat.mul_zero,Nat.add_zero] using s.begin
  | succ i ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact (ih (by omega)).next o s hi

theorem Receiving.staged (a : Receiving r k n t root d len i) :
    block r (k+t) i = (current r k n d).peek i := by
  unfold block Ring.peek
  apply congrArg List.ofFn
  funext j
  exact a.saved j.val j.isLt

theorem ReceiveStart.complete (s : ReceiveStart r k n root d len) (o : Ordinary r) :
    Receiving r k n (n+7*len) root d len len ∧
    Reached r (k+(n+7*len)) root 0x202630 ∧
    block r (k+(n+7*len)) len = (current r k n d).peek len := by
  have loop := s.prefix o (Nat.le_refl len)
  refine ⟨loop,?_,loop.staged⟩
  have h := loop.dest
  rw [pc,ite_eq_right (Nat.lt_irrefl len)] at h
  exact h

end JobChannel.HTTPS.Agent.Pipes
