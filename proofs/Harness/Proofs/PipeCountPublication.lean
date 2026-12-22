import Harness.Proofs.PipeJournalSilence

noncomputable section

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

structure Change (r : KernelRun) (k n : Nat) (d : Pipe) (out incoming : Bytes) : Prop where
  frames : Frames r k (n+1)
  write_eq : written r k n d = out
  read_eq : read r k n d = incoming
  active : (record r k (n+1) d).lost = none
  other : ∀ e, d ≠ e → Silent r k n e

def current (r : KernelRun) (k n : Nat) (d : Pipe) :=
  (record r k n d).view (slot r k n d)

theorem Count.advance {u : Nat} (h : Count r (k+n) d u) (ok : Frames r k n)
    (active : (record r k n d).lost = none) (bound : u ≤ chunkMax) :
    Change r k n d (bytes (current r k n d) (slot r k n d).buffer.used
      (u - (slot r k n d).buffer.used))
      ((current r k n d).peek ((slot r k n d).buffer.used - u)) := by
  have live : (slot r k (n+1) d).allocated = true := h.live.trans ((ok.valid d).1 active).1
  have used : (slot r k (n+1) d).buffer.used = u := h.used
  have rest : ∀ e, d ≠ e → Silent r k n e := fun e diff => (h.other e diff).silent ok
  refine ⟨ok.advance ?_,?_,?_,?_,rest⟩
  · intro e
    by_cases diff : d = e
    · subst e
      refine ⟨fun _ _ => Nat.le_trans (Nat.le_of_eq used) bound,?_⟩
      exact fun _ _ l _ => h.cells _ ((current r k n d).in_range l)
    exact (rest e diff).keep
  · unfold written increase pushed
    rw [ite_eq_left ⟨active,live⟩,used]
    unfold bytes
    apply congrArg List.ofFn
    funext x
    exact h.cells _ ((current r k n d).in_range _)
  · unfold read decrease popped
    rw [ite_eq_left ⟨active,live⟩,used]
    rfl
  · rw [record,update,ite_eq_left active,ite_eq_left live]
    rfl

theorem Count.push {len : Nat}
    (h : Count r (k+n) d ((slot r k n d).buffer.used + len))
    (ok : Frames r k n) (active : (record r k n d).lost = none)
    (bound : (slot r k n d).buffer.used + len ≤ chunkMax) :
    Change r k n d (bytes (current r k n d) (slot r k n d).buffer.used len) [] := by
  have event := h.advance ok active bound
  rw [Nat.add_sub_cancel_left,Nat.sub_eq_zero_of_le (Nat.le_add_right _ _)] at event
  simpa only [Ring.peek,List.ofFn_zero] using event

theorem Count.pop {len : Nat}
    (h : Count r (k+n) d ((slot r k n d).buffer.used - len))
    (ok : Frames r k n) (active : (record r k n d).lost = none)
    (bound : len ≤ (slot r k n d).buffer.used) :
    Change r k n d [] ((current r k n d).peek len) := by
  have event := h.advance ok active (Nat.le_trans (Nat.sub_le _ _) ((ok.valid d).1 active).2)
  rw [Nat.sub_eq_zero_of_le (Nat.sub_le _ _),Nat.sub_sub_self bound] at event
  simpa only [bytes,List.ofFn_zero] using event

end JobChannel.HTTPS.Agent.Pipes
