import Harness.Spec.Controller.Outbox
import Harness.Spec.Channel.Harness.AtomicBlockIO

set_option autoImplicit false
set_option maxHeartbeats 900000
namespace JobChannel.Controller.Outbox
open _root_.JobChannel.Harness _root_.JobChannel.Harness.Isolation _root_.JobChannel.Harness.Traffic _root_.JobChannel.Harness.Traffic.Atomic

inductive Lane : Pipe → Flow → Nat → Prop
  | command : Lane .command .command 1
  | request : Lane .request .request 3

variable {q q' : Traffic.Channel} {r : Ring} {b seen : Bytes} {f : Flow} {p : Pipe} {slot : Nat}

theorem Lane.writes (lane : Lane p f slot) : p.writes = true := by cases lane <;> rfl

theorem Lane.enqueue (lane : Lane p f slot) (h : Vacant r) (fit : Good b) :
    Outbox.put f (state r [] seen) p.fd b.length b = state (r.store b) [] seen := by
  have allowed : gate 2 1 p.fd b.length = true := by
    obtain ⟨lo,hi⟩ := fit
    unfold chunkMax at hi
    cases lane <;> simp [gate,Pipe.fd,lo,hi]
  have handle : has Isolation.initial 2 p.fd (.write f) := by cases lane <;> decide
  have writer : (End.write f).owner = some 2 := by cases lane <;> rfl
  have done : (r.write b).1 = r.store b := by
    have notFull := Nat.not_lt.mpr fit.2
    simp [Ring.write,List.take_of_length_le fit.2,h.reader,h.used,notFull]
  simp only [Outbox.put,state,act,allowed,handle,h.writer,and_self,writer,↓reduceIte,
    List.take_length,sendBlock,done]
  simp [Ring.store,h.used]

theorem Lane.read (lane : Lane p f slot) (h : Vacant r) (fit : Good b) :
    act f (state (r.store b) [] seen) (.read slot 0 b.length) =
      state ((r.store b).discard b.length) [] (seen ++ b) := by
  have allowed : gate slot 0 0 b.length = true := by
    obtain ⟨lo,hi⟩ := fit
    unfold chunkMax at hi
    cases lane <;> simp [gate,lo,hi]
  have handle : has Isolation.initial slot 0 (.read f) := by cases lane <;> decide
  have live : (r.store b).reader = true := h.reader
  have reader : ((End.read f).owner == some slot) = true := by cases lane <;> decide
  have used : (r.store b).used = b.length := by simp [Ring.store,h.used]
  have data : (r.store b).queue.data = b := by
    rw [r.store_fifo h.bounded b (by rw [h.used,Nat.zero_add]; exact fit.2)]
    simp [Ring.queue,Ring.peek,h.used]
  have read : (r.store b).read b.length =
      ((r.store b).discard b.length,.returned b.length,b) := by
    simp only [Ring.read,Nat.min_eq_left fit.2,ite_eq_right (Nat.ne_of_gt fit.1),used,
      Nat.min_self]
    rw [(r.store b).peek_take b.length (by rw [used]; exact Nat.le_refl _),data,List.take_length]
  simp [state,act,allowed,handle,live,reader,recvBlock,read]

def Drainable (f : Flow) (q : Traffic.Channel) (seen : Bytes) : Prop :=
  ∃ (xs : List Attempt) (r : Ring), Vacant r ∧ xs.foldl (act f) q = state r [] seen

theorem start (f : Flow) : Drainable f (Traffic.start []) [] :=
  ⟨[],_,vacant,rfl⟩

theorem Lane.drain (lane : Lane p f slot) (h : Vacant r) (fit : Good b) :
    Drainable f (state (r.store b) [] seen) (seen ++ b) :=
  ⟨[.read slot 0 b.length],_,drained h b,lane.read h fit⟩

end JobChannel.Controller.Outbox
