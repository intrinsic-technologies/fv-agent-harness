import Harness.Spec.Channel.Harness.Traffic

set_option autoImplicit false
set_option maxHeartbeats 700000
namespace JobChannel.Controller.Outbox

open _root_.JobChannel.Harness _root_.JobChannel.Harness.Isolation _root_.JobChannel.Harness.Traffic
variable {q q' r : Traffic.Channel} {fd n k : Nat} {flow : Flow} {raw sent : Bytes}

structure Ready (sent : Bytes) (q : Traffic.Channel) : Prop where
  valid : Valid sent q
  empty : q.remaining = []

theorem initial : Ready [] (Traffic.start []) := ⟨valid .command [] [],rfl⟩

theorem Ready.total (h : Ready sent q) : q.received ++ q.ring.queue.data = sent := by
  simpa only [h.empty,List.append_nil] using h.valid.exactBytes

theorem Ready.offered (h : Ready sent q) (raw : Bytes) :
    Valid (sent ++ raw) {q with remaining := raw} :=
  ⟨h.valid.authority,h.valid.capacity,congrArg (· ++ raw) h.total⟩

theorem Ready.step (h : Ready sent q) (f : Flow) (a : Attempt) : Ready sent (act f q a) := by
  refine ⟨h.valid.step f a,?_⟩
  cases a <;> simp only [act] <;> try exact h.empty
  all_goals split <;> simp [sendBlock,recvBlock,h.empty]

theorem Ready.after (h : Ready sent q) (f : Flow) (xs : List Attempt) :
    Ready sent (xs.foldl (act f) q) :=
  List.foldlRecOn (motive := Ready sent) xs (act f) (b := q) h (fun _ p a _ => p.step f a)

def put (f : Flow) (q : Traffic.Channel) (fd n : Nat) (raw : Bytes) :=
  act f {q with remaining := raw} (.write 2 fd n [])

theorem remains (f : Flow) (q : Traffic.Channel) (fd n : Nat) (raw : Bytes) :
    ∃ k, (put f q fd n raw).remaining = raw.drop k := by
  simp only [put,act]
  split
  · unfold sendBlock; exact ⟨_,rfl⟩
  · exact ⟨0,rfl⟩

def release (q : Traffic.Channel) := {q with remaining := []}

theorem Ready.put (h : Ready sent q) (f : Flow) (fd n : Nat) (raw : Bytes)
    (count : (Outbox.put f q fd n raw).remaining.length + k = raw.length) :
    Ready (sent ++ raw.take k) (release (Outbox.put f q fd n raw)) := by
  have post := (h.offered raw).step f (.write 2 fd n [])
  let t := Outbox.put f q fd n raw
  obtain ⟨u,eq⟩ := remains f q fd n raw
  rw [eq,List.length_drop] at count
  have same : t.remaining = raw.drop k := by
    rw [show t.remaining = raw.drop u from eq]
    by_cases small : u ≤ raw.length
    · rw [show u = k by omega]
    · rw [List.drop_of_length_le (by omega : raw.length ≤ u),
        List.drop_of_length_le (by omega : raw.length ≤ k)]
  have exactBytes : t.received ++ t.ring.queue.data ++ t.remaining = sent ++ raw := post.exactBytes
  rw [same] at exactBytes
  refine ⟨⟨post.authority,post.capacity,?_⟩,rfl⟩
  change t.received ++ t.ring.queue.data ++ [] = _
  rw [List.append_nil]
  apply List.append_cancel_right (bs := raw.drop k)
  rw [exactBytes,List.append_assoc,List.take_append_drop]

end JobChannel.Controller.Outbox
