import Harness.Spec.Channel.Harness.Ring
import Harness.Spec.Channel.Harness.Tools
import Harness.Spec.Channel.Padded.Advantage

set_option autoImplicit false
namespace JobChannel.Harness.Traffic
open Isolation

inductive Attempt where
  | edit (op : Operation)
  | write (slot fd n : Nat) (outsider : Bytes)
  | read (slot fd n : Nat)
  | noReaders
  | noWriters
  | idle
  deriving Repr, DecidableEq

structure Channel where
  descriptors : Table
  ring : Ring
  remaining : Bytes
  received : Bytes

def start (b : Bytes) : Channel := ⟨Isolation.initial,Ring.empty,b,[]⟩

def has (tab : Table) (s fd : Nat) (e : End) :=
  (tab s fd).bind Handle.endpoint = some e

instance (tab : Table) (s fd : Nat) (e : End) : Decidable (has tab s fd e) := by
  unfold has
  infer_instance

theorem owns {tab : Table} {s fd : Nat} {e : End} (ok : Safe tab)
    (access : has tab s fd e) : e.owner = some s := by
  obtain ⟨h,hh,cap⟩ := Option.bind_eq_some_iff.mp access
  exact (ok _ _ _ hh _ cap).2

def sendBlock (s : Channel) (b : Bytes) : Channel :=
  let next := (s.ring.write b).1
  {s with ring := next, remaining := s.remaining.drop (next.used - s.ring.used)}

def recvBlock (s : Channel) (n : Nat) (mine : Bool) : Channel :=
  let next := s.ring.read n
  {s with ring := next.1, received := s.received ++ if mine then next.2.2 else []}

def act (f : Flow) (s : Channel) : Attempt → Channel
  | .edit op => {s with descriptors := Isolation.step s.descriptors op}
  | .write who fd n other =>
    if gate who 1 fd n ∧ has s.descriptors who fd (.write f) ∧ s.ring.writer then
      sendBlock s ((if (End.write f).owner = some who then s.remaining else other).take n)
    else s
  | .read who fd n =>
    if gate who 0 fd n ∧ has s.descriptors who fd (.read f) ∧ s.ring.reader then
      recvBlock s n ((End.read f).owner == some who)
    else s
  | .noReaders => {s with ring := {s.ring with reader := false}}
  | .noWriters => {s with ring := {s.ring with writer := false}}
  | .idle => s

def deliver (f : Flow) (b : Bytes) (xs : List Attempt) := xs.foldl (act f) (start b)

structure Valid (input : Bytes) (s : Channel) : Prop where
  authority : Safe s.descriptors
  capacity : s.ring.Bounded
  exactBytes : s.received ++ s.ring.queue.data ++ s.remaining = input

variable {b : Bytes} {s : Channel}

private theorem written (r : Ring) (ok : r.Bounded) (input : Bytes) (n : Nat) :
    let next := (r.write (input.take n)).1
    next.queue.data ++ input.drop (next.used - r.used) = r.queue.data ++ input := by
  intro next
  have post : next.queue = (writePipe r.queue (input.take n)).1 :=
    congrArg Prod.fst (r.write_refines ok (input.take n)).2
  have len : next.used = next.queue.data.length := by simp [Ring.queue,Ring.peek]
  have old : r.used = r.queue.data.length := by simp [Ring.queue,Ring.peek]
  rw [len,old,post]
  rcases atomic_write r.queue (input.take n) with fail | ⟨success,_,_⟩
  · simp [fail]
  · rw [success,List.length_append, Nat.add_sub_cancel_left, List.append_assoc,
      List.take_take]
    have cut := List.take_append_drop (min chunkMax n) input
    rw [List.length_take]
    by_cases small : min chunkMax n ≤ input.length
    · rw [Nat.min_eq_left small, cut]
    · rw [Nat.min_eq_right (by omega : input.length ≤ min chunkMax n)]
      simp [List.take_of_length_le (by omega : input.length ≤ min chunkMax n)]

private theorem taken (r : Ring) (ok : r.Bounded) (n : Nat) :
    (r.read n).2.2 ++ (r.read n).1.queue.data = r.queue.data := by
  have eq := (r.read_refines ok n).2
  exact (congrArg (fun x : Queue × Outcome × Bytes => x.2.2 ++ x.1.data) eq).trans
    (read_fifo _ _)

theorem Valid.step (h : Valid b s) (f : Flow) (a : Attempt) : Valid b (act f s a) := by
  cases a with
  | edit op => exact ⟨h.authority.step op,h.capacity,h.exactBytes⟩
  | noReaders | noWriters | idle => exact ⟨h.authority,h.capacity,h.exactBytes⟩
  | write who fd n other =>
    simp only [act]
    split
    · rename_i allowed
      rw [ite_eq_left (owns h.authority allowed.2.1)]
      refine ⟨h.authority,(s.ring.write_refines h.capacity _).1,?_⟩
      simp only [sendBlock]
      rw [List.append_assoc,written s.ring h.capacity s.remaining n, ← List.append_assoc]
      exact h.exactBytes
    · exact h
  | read who fd n =>
    simp only [act]
    split
    · rename_i allowed
      rw [owns h.authority allowed.2.1,beq_self_eq_true]
      refine ⟨h.authority,(s.ring.read_refines h.capacity _).1,?_⟩
      change s.received ++ (s.ring.read n).2.2 ++ (s.ring.read n).1.queue.data ++ s.remaining = _
      rw [List.append_assoc s.received,taken _ h.capacity]
      exact h.exactBytes
    · exact h

theorem valid (f : Flow) (b : Bytes) (xs : List Attempt) :
    Valid b (deliver f b xs) := by
  have base : Valid b (start b) := ⟨initial_safe,by change 0 < chunkMax ∧ 0 ≤ chunkMax; decide,by simp [start,Ring.queue,Ring.peek,Ring.empty]⟩
  exact List.foldlRecOn (motive := Valid b) xs (act f) (b := start b) base
    (fun _ h a _ => h.step f a)

theorem reader_prefix (f : Flow) (b : Bytes) (xs : List Attempt) :
    (deliver f b xs).received <+: b := by
  have eq := (valid f b xs).exactBytes
  rw [List.append_assoc] at eq
  exact ⟨_,eq⟩

end JobChannel.Harness.Traffic
