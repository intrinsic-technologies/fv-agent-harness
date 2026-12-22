import Harness.Spec.Channel.Harness.AtomicBlockIO

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
namespace JobChannel.Controller.Inbox

open _root_.JobChannel.Harness _root_.JobChannel.Harness.Isolation _root_.JobChannel.Harness.Traffic _root_.JobChannel.Harness.Traffic.Atomic
inductive Lane : Pipe → Flow → Nat → Prop
  | reply : Lane .reply .reply 3
  | result : Lane .result .result 1

variable {f : Flow} {pipe : Pipe} {slot : Nat}
variable {q q' q₀ : Traffic.Channel} {b data rest seen input : Bytes} {i fd n : Nat} {r : Ring}

/-- The scheduler can run other slots, change descriptors or close endpoints.
Between two controller copies it may not discard a read made by that same controller. -/
inductive Event (f : Flow) : Traffic.Channel → Nat → Nat → Bytes → Traffic.Channel → Prop where
  | none (q : Traffic.Channel) (fd n : Nat) : Event f q fd n [] q
  | read {q q' : Traffic.Channel} {fd n : Nat} {b : Bytes} (xs : List Attempt)
      (before : q' = xs.foldl (act f) q) (same : q'.received = q.received)
      (copied : (act f q' (.read 2 fd n)).received = q'.received ++ b) :
      Event f q fd n b (act f q' (.read 2 fd n))

theorem Event.next (h : Event f q fd n b q') (ok : Valid input q) :
    Valid input q' ∧ q'.received = q.received ++ b := by
  cases h with
  | none => exact ⟨ok,(List.append_nil _).symm⟩
  | read xs eq same copied =>
    subst_vars
    have next := List.foldlRecOn (motive := Valid input) xs (act f) (b := q) ok
      (fun _ h a _ => h.step f a)
    exact ⟨next.step f _,copied.trans (by rw [same])⟩

theorem initValid (input : Bytes) : Valid input (Traffic.start input) := valid .reply input []

theorem isPrefix (h : Valid input q) : q.received <+: input := by
  have eq := h.exactBytes
  rw [List.append_assoc] at eq
  exact ⟨_,eq⟩

def put (slot : Nat) (b : Bytes) := Attempt.write slot 1 b.length []

theorem Lane.write (a : Lane pipe f slot) (h : Vacant r) (fit : Good b) :
    act f (state r (b ++ rest) seen) (put slot b) = state (r.store b) rest seen := by
  have allowed : gate slot 1 1 b.length = true := by
    obtain ⟨lo,hi⟩ := fit
    unfold chunkMax at hi
    cases a <;> simp [gate,lo,hi]
  have handle : has Isolation.initial slot 1 (.write f) := by cases a <;> decide
  have writer : (End.write f).owner = some slot := by cases a <;> rfl
  have done : (r.write b).1 = r.store b := by
    have notFull := Nat.not_lt.mpr fit.2
    simp [Ring.write,List.take_of_length_le fit.2,h.reader,h.used,notFull]
  simp only [put,state,act,allowed,handle,h.writer,and_self,writer,↓reduceIte,
    List.take_left,sendBlock,done]
  simp [Ring.store,h.used]

theorem Lane.read (a : Lane pipe f slot) (h : Vacant r) (pos : 0 < b.length) (len : b.length ≤ n)
    (cap : n ≤ chunkMax) :
    act f (state (r.store b) rest seen) (.read 2 pipe.fd n) =
      state ((r.store b).discard b.length) rest (seen ++ b) := by
  have small := Nat.le_trans len cap
  have allowed : gate 2 0 pipe.fd n = true := by
    have lo : 0 < n := Nat.lt_of_lt_of_le pos len
    unfold chunkMax at cap
    cases a <;> simp [gate,Pipe.fd,lo,cap]
  have handle : has Isolation.initial 2 pipe.fd (.read f) := by cases a <;> decide
  have live : (r.store b).reader = true := h.reader
  have reader : ((End.read f).owner == some 2) = true := by cases a <;> decide
  have used : (r.store b).used = b.length := by simp [Ring.store,h.used]
  have data : (r.store b).queue.data = b := by
    rw [r.store_fifo h.bounded b (by rw [h.used,Nat.zero_add]; exact small)]
    simp [Ring.queue,Ring.peek,h.used]
  have read : (r.store b).read n =
      ((r.store b).discard b.length,.returned b.length,b) := by
    simp only [Ring.read,Nat.min_eq_left cap,ite_eq_right (by omega : ¬ n = 0),used,
      ite_eq_right (Nat.ne_of_gt pos),Nat.min_eq_right len]
    rw [(r.store b).peek_take b.length (by rw [used]; exact Nat.le_refl _),data,List.take_length]
  simp [state,act,allowed,handle,live,reader,recvBlock,read]

theorem Lane.commit (a : Lane pipe f slot) (h : Vacant r) (len : b.length ≤ n) (cap : n ≤ chunkMax) :
    ∃ r', Vacant r' ∧ Event f (state r (b ++ rest) seen) pipe.fd n b (state r' rest (seen ++ b)) := by
  by_cases empty : b = []
  · simp only [empty,List.nil_append,List.append_nil]
    exact ⟨r,h,.none _ _ _⟩
  have fit : Good b := ⟨List.length_pos_iff.mpr empty,Nat.le_trans len cap⟩
  refine ⟨_,drained h b,?_⟩
  rw [← a.read h fit.1 len cap]
  exact .read [put slot b] (a.write h fit).symm rfl
    (by rw [a.read h fit.1 len cap]; rfl)

end JobChannel.Controller.Inbox
