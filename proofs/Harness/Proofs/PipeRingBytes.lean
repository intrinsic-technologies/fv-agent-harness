import Harness.Proofs.ServiceLaunchAtEntry
import Harness.Spec.Channel.Harness.Ring
import Harness.Spec.Agent.Pipes

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace JobChannel.HTTPS.Agent.Pipes
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout
open _root_.JobChannel.Harness Harness.Spec.Runtime

variable {j : Journal} {m : Ram} {a b : Slot} {d : Pipe}

theorem initial (h : Open m) (d : Pipe) :
    empty.Valid (sample m d) ∧ (sample m d).buffer.head = empty.front ∧
      (sample m d).buffer.reader = true ∧ (sample m d).buffer.writer = true := by
  obtain ⟨live,rd,wr,pos,n⟩ := h.empty (index d)
  simp only [Journal.Valid,Journal.rest,Journal.view,Journal.front,sample,base,empty,
    live,rd,wr,pos,n,Ring.queue,Ring.peek]
  simp
  exact congrArg UInt32.toNat n

theorem length_data (r : Ring) : r.queue.data.length = r.used := by
  simp [Ring.queue,Ring.peek]

theorem Journal.Valid.size (h : j.Valid a) (active : j.lost = none) :
    j.sent.length = j.taken.length + a.buffer.used := by
  rw [← h.2, List.length_append,Journal.rest,active,Option.getD_none,length_data]
  rfl

theorem Journal.Valid.prefixOf (h : j.Valid a) : j.taken <+: j.sent := ⟨_,h.2⟩

theorem Journal.Valid.remaining (h : j.Valid a) :
    j.sent.drop j.taken.length = j.rest a := by rw [← h.2,List.drop_left]

theorem bytes_length (r : Ring) (lo n : Nat) : (bytes r lo n).length = n := by simp [bytes]

theorem bytes_zero (r : Ring) (n : Nat) : bytes r 0 n = r.peek n := by
  simp [bytes,Ring.peek]

theorem bytes_add (r : Ring) (lo n k : Nat) :
    bytes r lo (n+k) = bytes r lo n ++ bytes r (lo+n) k := by
  apply List.ext_getElem
  · simp [bytes]
  · intro i hi _
    by_cases lt : i < n
    · rw [List.getElem_append_left (by simpa only [bytes_length] using lt)]
      simp [bytes]
    · rw [List.getElem_append_right (by rw [bytes_length]; omega)]
      simp only [bytes,List.getElem_ofFn,List.length_ofFn]
      rw [show lo+n+(i-n) = lo+i by omega]

theorem bytes_shift (r : Ring) (lo n : Nat) :
    bytes r lo n = ({r with head := r.index lo} : Ring).peek n := by
  apply List.ext_getElem
  · simp [bytes,Ring.peek]
  · intro i _ _
    simp only [bytes,Ring.peek,List.getElem_ofFn,Ring.index]
    rw [Nat.mod_add_mod,Nat.add_assoc]

theorem Same.peek {r t : Ring} {n : Nat} (eq : Same r t n) (pos : r.head = t.head) :
    t.peek n = r.peek n := by
  apply List.ext_getElem
  · simp [Ring.peek]
  · intro i hi _
    simp only [Ring.peek,List.getElem_ofFn,Ring.index,← pos]
    exact eq i (by simpa [Ring.peek] using hi)

theorem Same.all {r t : Ring} (eq : ∀ i < chunkMax, t.atIndex i = r.atIndex i)
    (n : Nat) : Same r t n := fun i _ => eq _ (r.in_range i)

end JobChannel.HTTPS.Agent.Pipes
