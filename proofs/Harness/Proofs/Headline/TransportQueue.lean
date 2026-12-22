import Harness.Proofs.SpecSupport.Network.TCP.Sender

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
namespace Harness.Proofs.Headline.Transport

open JobChannel (Bytes)
open JobChannel.Network.TCP

structure Tracked (first : UInt32) (input : Bytes) (q : Queue) (frames : Nat) : Prop where
  valid : Queue.Valid first input q
  bound : input.length + q.flight ≤ frames * 1460 + q.buf.length + q.pending.length

variable {first : UInt32} {input : Bytes} {q : Queue} {frames : Nat}

theorem Tracked.start (first : UInt32) (frames : Nat) :
    Tracked first [] (Queue.start first) frames :=
  ⟨Queue.initial _, by simp [Queue.start,Queue.flight,distance]⟩

theorem Tracked.moreFrames (h : Tracked first input q frames) :
    Tracked first input q (frames+1) := by
  exact ⟨h.valid, Nat.le_trans h.bound
    (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_right 1460 (Nat.le_succ _)) _) _)⟩

theorem Tracked.offer (h : Tracked first input q frames) (bs : Bytes) :
    Tracked first (input ++ bs) (q.offer bs) frames := by
  refine ⟨h.valid.offer _,?_⟩
  have := h.bound
  change (input ++ bs).length + q.flight ≤
    frames * 1460 + q.buf.length + (q.pending ++ bs).length
  rw [List.length_append,List.length_append]
  omega

theorem Tracked.load (h : Tracked first input q frames) (n : Nat) :
    Tracked first input (q.load n) frames := by
  refine ⟨h.valid.load _,?_⟩
  have := h.bound
  let m := min n (capacity - q.buf.length)
  change input.length + q.flight ≤ frames * 1460 +
    (q.buf ++ q.pending.take m).length + (q.pending.drop m).length
  rw [List.length_append,List.length_take,List.length_drop]
  omega

theorem Tracked.rewind (h : Tracked first input q frames) :
    Tracked first input q.rewind frames := by
  refine ⟨h.valid.rewind,?_⟩
  have := h.bound
  simp only [Queue.rewind,Queue.flight,distance,UInt32.sub_self,UInt32.toNat_zero]
  omega

theorem Tracked.ack (h : Tracked first input q frames) (v : UInt32) :
    Tracked first input (q.ack v) frames := by
  refine ⟨h.valid.ack _,?_⟩
  have bound := h.bound
  have live := h.valid.2.1
  have room := h.valid.1
  unfold capacity at room
  dsimp only [Queue.ack]
  split
  · exact bound
  next within =>
    let n := distance q.una v
    have fits : n ≤ q.flight := Nat.le_of_not_gt (not_or.mp within).2
    have step : v + (q.flight - n).toUInt32 = q.nxt := by
      rw [← show q.una + n.toUInt32 = v from at_distance _ _,shift,Nat.add_sub_of_le fits]
      exact at_distance _ _
    have eq : distance v q.nxt = q.flight - n := by
      exact (congrArg (distance v) step.symm).trans (distance_of_add _ _ (by omega))
    change input.length + distance v q.nxt ≤
      frames * 1460 + (q.buf.drop n).length + q.pending.length
    rw [eq,List.length_drop]
    omega

private theorem flight_add (h : Tracked first input q frames) (mss wnd : UInt16) :
    (q.advance mss wnd).flight = q.flight + q.count mss wnd := by
  have room := h.valid.1
  have live := h.valid.2.1
  unfold capacity at room
  have small : q.flight + q.count mss wnd < 2^32 := by unfold Queue.count; omega
  change distance q.una (q.nxt + (q.count mss wnd).toUInt32) = _
  have next : q.una + (q.flight + q.count mss wnd).toUInt32 =
      q.nxt + (q.count mss wnd).toUInt32 := by
    rw [← shift,show q.una + q.flight.toUInt32 = q.nxt from at_distance _ _]
  rw [← next,distance_of_add _ _ small]

theorem Tracked.advance (h : Tracked first input q frames) (mss wnd : UInt16) :
    Tracked first input (q.advance mss wnd) (frames+1) := by
  refine ⟨h.valid.advance _ _,?_⟩
  have := h.bound
  rw [flight_add h]
  change input.length + (q.flight + q.count mss wnd) ≤
    (frames+1) * 1460 + q.buf.length + q.pending.length
  unfold Queue.count
  omega

theorem Tracked.slice (h : Tracked first input q frames) (cap : frames ≤ 1048576)
    (mss wnd : UInt16) :
    let offset := (q.nxt - first).toNat
    let b := q.bytes mss wnd
    offset + b.length ≤ input.length ∧ (input.drop offset).take b.length = b := by
  obtain ⟨room,live,old,layout,base⟩ := h.valid
  let prefixBytes := old ++ q.buf.take q.flight
  let suffix := (q.buf.drop q.flight).drop (q.count mss wnd) ++ q.pending
  have len : prefixBytes.length = old.length + q.flight := by
    unfold prefixBytes
    rw [List.length_append,List.length_take,Nat.min_eq_left live]
  have small : prefixBytes.length < 2^32 := by
    have bound := h.bound
    rw [layout,List.length_append,List.length_append] at bound
    omega
  have seq : q.nxt = first + prefixBytes.length.toUInt32 := by
    rw [len,← shift,← base]
    exact (at_distance _ _).symm
  have off : (q.nxt - first).toNat = prefixBytes.length :=
    (congrArg (distance first) seq).trans (distance_of_add _ _ small)
  have parts : input = prefixBytes ++ q.bytes mss wnd ++ suffix := by
    unfold prefixBytes Queue.bytes suffix
    rw [List.append_assoc _ _ (_ ++ _),← List.append_assoc _ (List.drop _ _) q.pending,
      List.take_append_drop,← List.append_assoc _ _ q.pending,
      List.append_assoc old,List.take_append_drop]
    exact layout
  dsimp only
  rw [off,parts]
  constructor
  · simp only [List.length_append]
    omega
  · rw [List.append_assoc,List.drop_left,List.take_left]

end Harness.Proofs.Headline.Transport
