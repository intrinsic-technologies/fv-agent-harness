import Harness.Proofs.PipeRingBytes
import Harness.Spec.Agent.Pipes

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace JobChannel.HTTPS.Agent.Pipes
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout
open _root_.JobChannel.Harness Harness.Spec.Runtime
variable {j : Journal} {m : Ram} {a b : Slot} {d : Pipe}

theorem popped_length (j : Journal) (a b : Slot) :
    (popped j a b).length = a.buffer.used - b.buffer.used := by
  simp [popped,Ring.peek]

theorem pushed_nil (j : Journal) (h : b.buffer.used ≤ a.buffer.used) : pushed j a b = [] := by
  simp [pushed,bytes,Nat.sub_eq_zero_of_le h]

theorem popped_nil (j : Journal) (h : a.buffer.used ≤ b.buffer.used) : popped j a b = [] := by
  simp [popped,Ring.peek,Nat.sub_eq_zero_of_le h]

theorem next_head (j : Journal) (a b : Slot) :
    (commit j a b).front = (j.view b).index (a.buffer.used - b.buffer.used) := by
  rw [Journal.front,commit,List.length_append,popped_length]
  change _ = (j.taken.length % chunkMax + _) % chunkMax
  rw [Nat.mod_add_mod]

theorem Keeps.fifo (h : Keeps j a b) :
    popped j a b ++ ((commit j a b).view b).queue.data =
    (j.view a).queue.data ++ pushed j a b := by
  have eq := Same.peek h rfl
  rcases Nat.le_total a.buffer.used b.buffer.used with plus | minus
  · have pos : (commit j a b).front = j.front := by
      rw [commit,popped_nil j plus,List.append_nil]
      rfl
    have split := bytes_add (j.view b) 0 a.buffer.used (b.buffer.used-a.buffer.used)
    rw [Nat.add_sub_of_le plus,Nat.zero_add,bytes_zero,bytes_zero,eq] at split
    rw [popped_nil j plus,List.nil_append,Journal.view,pos]
    exact split
  · let n := a.buffer.used - b.buffer.used
    have split := bytes_add (j.view b) 0 n b.buffer.used
    rw [show n+b.buffer.used = a.buffer.used by unfold n; omega,
      Nat.zero_add,bytes_zero,bytes_zero,eq,bytes_shift] at split
    have keep : (j.view b).peek n = (j.view a).peek n :=
      Same.peek (fun i lt => h i (Nat.lt_of_lt_of_le lt (Nat.sub_le _ _))) rfl
    rw [keep] at split
    rw [pushed_nil j minus,List.append_nil,Journal.view,next_head]
    exact split.symm

theorem Journal.Valid.commit (h : j.Valid a) (live : j.lost = none) (now : b.allocated = true)
    (step : Preserves j a b) : (Pipes.commit j a b).Valid b := by
  refine ⟨fun _ => ⟨now,step.capacity live now⟩,?_⟩
  have prior : j.taken ++ (j.view a).queue.data = j.sent := by simpa [rest,live] using h.2
  have eq := Keeps.fifo (step.cells live now)
  change j.taken ++ popped j a b ++ ((Pipes.commit j a b).view b).queue.data =
    j.sent ++ pushed j a b
  rw [List.append_assoc,eq,← List.append_assoc,prior]

theorem Journal.Valid.update (h : j.Valid a) (step : Preserves j a b) :
    (Pipes.update j a b).Valid b := by
  unfold Pipes.update
  cases live : j.lost with
  | some lost =>
    simp only [reduceCtorEq,↓reduceIte]
    exact ⟨fun wrong => by rw [live] at wrong; contradiction,by simpa [rest,live] using h.2⟩
  | none =>
    cases now : b.allocated with
    | false =>
      simp only [↓reduceIte,Bool.false_eq_true]
      exact ⟨fun wrong => by contradiction,by simpa [rest,retire,live] using h.2⟩
    | true =>
      simp only [↓reduceIte]
      exact h.commit live now step

theorem steady (active : j.lost = none) (live : b.allocated = true)
    (stable : a.buffer.used = b.buffer.used) : update j a b = j := by
  simp only [update,active,live,↓reduceIte,commit,pushed_nil j (Nat.le_of_eq stable.symm),
    popped_nil j (Nat.le_of_eq stable),List.append_nil]
  exact congrArg (fun x => Journal.mk j.sent j.taken x) active.symm

theorem frozen (lost : j.lost ≠ none) : update j a b = j := by rw [update,ite_eq_right lost]

end JobChannel.HTTPS.Agent.Pipes
