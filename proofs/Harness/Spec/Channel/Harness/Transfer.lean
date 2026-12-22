import Harness.Spec.Channel.Harness.Frames

set_option autoImplicit false
namespace JobChannel.Harness

inductive Outcome where
  | park
  | returned (value : Int)
  deriving DecidableEq, Repr

inductive Finish where
  | complete | failed | waiting
  deriving DecidableEq, Repr

structure Transfer where
  sent : Bytes
  pending : Bytes
  status : Finish
  rest : List Outcome
  deriving DecidableEq, Repr

def count (b : Bytes) := min b.length chunkMax

def transfer (b : Bytes) (rs : List Outcome) : Transfer :=
  match rs with
  | [] => if b.isEmpty then ⟨[], [], .complete, []⟩ else ⟨[], b, .waiting, []⟩
  | r :: rs =>
    if b.isEmpty then ⟨[], [], .complete, r :: rs⟩ else
    match r with
    | .park => transfer b rs
    | .returned n =>
      if 0 < n ∧ n.toNat ≤ count b then
        let next := transfer (b.drop n.toNat) rs
        { next with sent := b.take n.toNat ++ next.sent }
      else ⟨[], b, .failed, rs⟩

theorem count_bounds {b : Bytes} (h : b ≠ []) :
    0 < count b ∧ count b ≤ 4096 ∧ count b ≤ b.length := by
  have : 0 < b.length := List.length_pos_iff.mpr h
  unfold count chunkMax
  omega

theorem transfer_empty (rs : List Outcome) : transfer [] rs = ⟨[],[],.complete,rs⟩ := by
  cases rs <;> rfl

theorem park_preserves {b : Bytes} (h : b ≠ []) (rs : List Outcome) :
    transfer b (.park :: rs) = transfer b rs := by
  simp [transfer, h]

theorem invalid_stops {b : Bytes} (h : b ≠ []) (n : Int) (rs : List Outcome)
    (bad : n ≤ 0 ∨ count b < n.toNat) :
    transfer b (.returned n :: rs) = ⟨[],b,.failed,rs⟩ := by
  have no : ¬(0 < n ∧ n.toNat ≤ count b) := by omega
  rw [transfer]
  simp only [ite_eq_right no]
  simp [h]

theorem transfer_partition (b : Bytes) (rs : List Outcome) :
    (transfer b rs).sent ++ (transfer b rs).pending = b ∧
    ((transfer b rs).status = .complete ↔ (transfer b rs).pending = []) := by
  induction rs generalizing b with
  | nil => cases b <;> simp [transfer]
  | cons r rs ih =>
    by_cases empty : b = []
    · subst b; simp [transfer_empty]
    cases r with
    | park => rw [park_preserves empty]; exact ih _
    | returned n =>
      by_cases ok : 0 < n ∧ n.toNat ≤ count b
      · have recStep := ih (b.drop n.toNat)
        simp [transfer, empty, ok, List.append_assoc, recStep.1, recStep.2]
      · rw [invalid_stops empty n rs (by omega)]
        simp [empty]

theorem transfer_prefix (b : Bytes) (rs : List Outcome) :
    (transfer b rs).sent <+: b ∧
    ((transfer b rs).status = .complete → (transfer b rs).sent = b) := by
  obtain ⟨e, iff⟩ := transfer_partition b rs
  exact ⟨⟨_, e⟩, fun c => by simpa [iff.mp c] using e⟩

def send (f : Frame) (rs : List Outcome) : Transfer :=
  let first := transfer f.header rs
  if first.status = .complete then
    let second := transfer f.body first.rest
    { second with sent := first.sent ++ second.sent }
  else { first with pending := first.pending ++ f.body }

theorem send_partition (f : Frame) (rs : List Outcome) :
    (send f rs).sent ++ (send f rs).pending = f.bytes ∧
    ((send f rs).status = .complete → (send f rs).sent = f.bytes) := by
  obtain ⟨first, _⟩ := transfer_partition f.header rs
  obtain ⟨_, firstDone⟩ := transfer_prefix f.header rs
  obtain ⟨second, _⟩ := transfer_partition f.body (transfer f.header rs).rest
  obtain ⟨_, secondDone⟩ := transfer_prefix f.body (transfer f.header rs).rest
  by_cases hd : (transfer f.header rs).status = .complete
  · simp only [send, hd, ite_true, firstDone hd, List.append_assoc, second, Frame.bytes]
    exact ⟨trivial, fun done => by rw [secondDone done]⟩
  · simp [send, hd, Frame.bytes, ← List.append_assoc, first]

/-- The stream of actual transfers respects atomic writes when the kernel services
each pipe write. -/
structure Queue where
  data : Bytes
  reader : Bool
  writer : Bool
  deriving DecidableEq, Repr

def readPipe (q : Queue) (n : Nat) : Queue × Outcome × Bytes :=
  let want := min n chunkMax
  if want = 0 then (q, .returned 0, [])
  else if q.data.isEmpty then (q, if q.writer then .park else .returned 0, [])
  else
    let b := q.data.take want
    ({q with data := q.data.drop want}, .returned b.length, b)

def writePipe (q : Queue) (b : Bytes) : Queue × Outcome :=
  let block := b.take chunkMax
  if !q.reader then (q, .returned (-32))
  else if chunkMax < q.data.length + block.length then (q, .park)
  else ({q with data := q.data ++ block}, .returned block.length)

theorem read_fifo (q : Queue) (n : Nat) :
    (readPipe q n).2.2 ++ (readPipe q n).1.data = q.data := by
  simp only [readPipe]
  split <;> simp
  split <;> simp

theorem atomic_write (q : Queue) (b : Bytes) :
    (writePipe q b).1 = q ∨
    ((writePipe q b).1.data = q.data ++ b.take chunkMax ∧
      (writePipe q b).2 = .returned (count b) ∧
      (writePipe q b).1.data.length ≤ chunkMax) := by
  simp only [writePipe]
  split <;> try exact Or.inl rfl
  split <;> try exact Or.inl rfl
  rename_i room
  right
  simp [count, List.length_take] at room ⊢
  omega

end JobChannel.Harness
