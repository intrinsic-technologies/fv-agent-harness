import Harness.Proofs.SpecSupport.Network.TCP.Filter

set_option autoImplicit false
namespace JobChannel.Network.TCP
open Kernel.Spec.PacketFilter Fixture

def capacity := 131072
def distance (first last : UInt32) := (last - first).toNat

theorem at_distance (a b : UInt32) : a + (distance a b).toUInt32 = b := by
  rw [UInt32.add_comm]
  simp [distance]

theorem distance_of_add (a : UInt32) (n : Nat) (small : n < 2^32) :
    distance a (a + n.toUInt32) = n := by
  rw [distance,UInt32.add_comm,UInt32.add_sub_cancel]
  exact Nat.mod_eq_of_lt small

theorem shift (a : UInt32) (m n : Nat) :
    a + m.toUInt32 + n.toUInt32 = a + (m + n).toUInt32 := by
  simp only [Nat.toUInt32,UInt32.ofNat_add,UInt32.add_assoc]

structure Queue where
  una : UInt32
  nxt : UInt32
  buf : Bytes
  pending : Bytes

namespace Queue

def start (origin : UInt32) : Queue := ⟨origin,origin,[],[]⟩

def flight (q : Queue) := distance q.una q.nxt

def offer (q : Queue) (bs : Bytes) := {q with pending := q.pending ++ bs}

def load (q : Queue) (n : Nat) :=
  let count := min n (capacity - q.buf.length)
  {q with buf := q.buf ++ q.pending.take count, pending := q.pending.drop count}

def ack (q : Queue) (v : UInt32) :=
  let count := distance q.una v
  if count = 0 ∨ q.flight < count then q
  else {q with una := v, buf := q.buf.drop count}

def rewind (q : Queue) := {q with nxt := q.una}

def count (q : Queue) (mss wnd : UInt16) :=
  min (q.buf.length - q.flight)
    (min (min mss.toNat 1460) (min wnd.toNat 32768 - q.flight))

def bytes (q : Queue) (mss wnd : UInt16) :=
  (q.buf.drop q.flight).take (q.count mss wnd)

def advance (q : Queue) (mss wnd : UInt16) :=
  {q with nxt := q.nxt + (q.count mss wnd).toUInt32}

def Valid (origin : UInt32) (input : Bytes) (q : Queue) :=
  q.buf.length ≤ capacity ∧ q.flight ≤ q.buf.length ∧
  ∃ retired : Bytes, input = retired ++ q.buf ++ q.pending ∧
    q.una = origin + retired.length.toUInt32

variable {origin : UInt32} {input : Bytes} {q : Queue}

theorem initial (origin : UInt32) : Valid origin [] (start origin) := by
  exact ⟨Nat.zero_le _,by simp [flight,distance,start],[],rfl,by simp [start]⟩

theorem Valid.offer (ok : Valid origin input q) (bs : Bytes) :
    Valid origin (input ++ bs) (q.offer bs) := by
  obtain ⟨room,ahead,pre,layout,base⟩ := ok
  exact ⟨room,ahead,pre,by simp [Queue.offer,layout],base⟩

theorem Valid.load (ok : Valid origin input q) (n : Nat) :
    Valid origin input (q.load n) := by
  obtain ⟨room,ahead,pre,layout,base⟩ := ok
  refine ⟨?_,?_,pre,?_,base⟩
  · simp only [Queue.load,List.length_append,List.length_take]
    omega
  · simp only [Queue.load,List.length_append]
    exact Nat.le_trans ahead (Nat.le_add_right _ _)
  · simp [Queue.load,layout,List.append_assoc,List.take_append_drop]

theorem Valid.rewind (ok : Valid origin input q) : Valid origin input q.rewind := by
  obtain ⟨room,_,pre,layout,base⟩ := ok
  exact ⟨room,by simp [Queue.rewind,flight,distance],pre,layout,base⟩

theorem Valid.ack (ok : Valid origin input q) (v : UInt32) :
    Valid origin input (q.ack v) := by
  dsimp only [Queue.ack]
  split
  · exact ok
  next within =>
    obtain ⟨room,ahead,pre,layout,base⟩ := ok
    let n := distance q.una v
    have fits : n ≤ q.flight := Nat.le_of_not_gt (not_or.mp within).2
    have step : v + (q.flight - n).toUInt32 = q.nxt := by
      calc
        _ = q.una + n.toUInt32 + (q.flight - n).toUInt32 := by rw [show q.una + n.toUInt32 = v from at_distance _ _]
        _ = q.nxt := by rw [shift,Nat.add_sub_of_le fits]; exact at_distance _ _
    have eq : distance v q.nxt = q.flight - n := by
      have small : q.flight - n < 2^32 := by unfold capacity at room; omega
      exact (congrArg (distance v) step.symm).trans (distance_of_add _ _ small)
    refine ⟨?_,?_,pre ++ q.buf.take n,?_,?_⟩
    · simp only [List.length_drop]
      omega
    · change distance v q.nxt ≤ (q.buf.drop n).length
      rw [eq,List.length_drop]
      omega
    · change input = pre ++ q.buf.take n ++ q.buf.drop n ++ q.pending
      rw [List.append_assoc pre (q.buf.take n),List.take_append_drop,layout]
    · change v = origin + (pre ++ q.buf.take n).length.toUInt32
      rw [List.length_append,List.length_take,Nat.min_eq_left (by omega),← shift,← base]
      exact (at_distance _ _).symm

theorem Valid.advance (ok : Valid origin input q) (mss wnd : UInt16) :
    Valid origin input (q.advance mss wnd) := by
  obtain ⟨room,ahead,pre,layout,base⟩ := ok
  let n := q.count mss wnd
  have next : q.flight + n ≤ q.buf.length := by unfold n count; omega
  have small : q.flight + n < 2^32 := by unfold capacity at room; omega
  refine ⟨room,?_,pre,layout,base⟩
  change distance q.una (q.nxt + n.toUInt32) ≤ q.buf.length
  have atNext : q.una + (q.flight+n).toUInt32 = q.nxt + n.toUInt32 := by
    rw [← shift,show q.una + q.flight.toUInt32 = q.nxt from at_distance _ _]
  rw [← atNext,distance_of_add _ _ small]
  exact next

end Queue

end JobChannel.Network.TCP
