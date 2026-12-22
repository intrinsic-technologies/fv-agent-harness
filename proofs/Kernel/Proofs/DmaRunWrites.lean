import Kernel.Proofs.DmaRunBurst
import Kernel.Proofs.DmaRunInputs

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {cfg : Ena.Config} {m : Ram} {s t u : Kernel.Proofs.Checked.Ena.Step cfg m}
  {A B : Nat → Prop} {P : Addr → Prop}

def WritesIn (s t : Kernel.Proofs.Checked.Ena.Step cfg m) (A : Nat → Prop) : Prop :=
  ∃ ws, t.journal = s.journal ++ ws ∧ ∀ w ∈ ws, A w.addr.toNat

theorem Burst.writesIn {xs : List Nat} {c : DmaCause} (h : Burst s t c xs)
    (inside : ∀ a ∈ xs, A a) : WritesIn s t A := by
  obtain ⟨ws,eq,addresses,_⟩ := h
  refine ⟨ws,eq,fun w hw => inside _ ?_⟩
  rw [← addresses]
  exact List.mem_map_of_mem hw

namespace WritesIn

theorem refl (s : Kernel.Proofs.Checked.Ena.Step cfg m) : WritesIn s s A :=
  ⟨[],(List.append_nil _).symm,by simp⟩

theorem trans (h : WritesIn s t A) (g : WritesIn t u A) : WritesIn s u A := by
  obtain ⟨xs,hx,ax⟩ := h
  obtain ⟨ys,hy,ay⟩ := g
  refine ⟨xs ++ ys,by rw [hy,hx,List.append_assoc],?_⟩
  exact fun w hw => (List.mem_append.mp hw).elim (ax w) (ay w)

theorem mono (h : WritesIn s t A) (imp : ∀ a, A a → B a) : WritesIn s t B := by
  obtain ⟨xs,hx,ax⟩ := h
  exact ⟨xs,hx,fun w hw => imp _ (ax w hw)⟩

theorem away (h : WritesIn s t A) (before : JournalAway P s.journal)
    (miss : ∀ p : Addr, A p.toNat → ¬ P p) : JournalAway P t.journal := by
  obtain ⟨ws,eq,inside⟩ := h
  rw [eq]
  exact before.append (fun w hw => miss _ (inside w hw))

theorem frame (h : WritesIn s t A) (miss : ∀ p : Addr, A p.toNat → ¬ P p) :
    Frame P s.ram t.ram := by
  obtain ⟨ws,eq,inside⟩ := h
  have disjoint : JournalAway P ws := fun w hw => miss _ (inside w hw)
  have pre : replayWrites m s.journal = s.ram := s.replayed
  have post : replayWrites m t.journal = t.ram := t.replayed
  rw [eq,replayWrites,List.foldl_append] at post
  rw [← pre,← post]
  exact disjoint.replay _

theorem ctrl (h : WritesIn s t A) (c : ControllerState) : WritesIn s (withCtrl t c) A := h

end WritesIn

end Kernel.Proofs.Direct.DmaRun
