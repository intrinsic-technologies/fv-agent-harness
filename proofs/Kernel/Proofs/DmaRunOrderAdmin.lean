import Kernel.Proofs.DmaRunOrder
import Kernel.Proofs.ServiceTailStage
import Kernel.Proofs.EgressRunProgress

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena
open scoped Service
open Service.Shadow (Upon)
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {cfg : Ena.Config} {m : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m} {d : Ena.Device}

def PastReset (d : Ena.Device) : Prop :=
  (d.resetting = false → d.resetFinished = true) ∧
  (d.ctrl.groups = 0 → d.ctrl.disabled = true) ∧
  (d.tx ≠ none → d.ctrl.txCqDestroyed = false)

namespace PastReset

theorem ordered {p n : Nat} (h : PastReset d) (groups : d.ctrl.groups = 0)
    (phase : EgressRun.OnTx d p n) (head : d.adminHead = 11) (awake : d.resetting = false) :
    Ordered d := by
  have tx : d.ctrl.txSqDestroyed = false ∧ d.tx ≠ none := by
    cases phase with
    | queued a | pending a | done a =>
      obtain ⟨q,eq,_⟩ := a.queue
      exact ⟨a.enabled,by simp [eq]⟩
  unfold Ordered
  rw [head]
  exact fun _ _ => ⟨fun _ => awake,tx.1,h.2.2 tx.2,fun _ => ⟨h.1 awake,h.2.1 groups⟩⟩

private theorem words (t : Kernel.Proofs.Checked.Ena.Step cfg m) (a : Nat) (ws : List Nat) :
    (putWords t a ws).nic = t.nic := by
  unfold putWords
  apply List.foldlRecOn (motive := fun u : Kernel.Proofs.Checked.Ena.Step cfg m => u.nic = t.nic) _ _ rfl
  intro u ih _ _
  exact (RunService.field_nic u _ _ _ _).trans ih

private theorem create_cq (h : PastReset s.nic) (cmd : ByteArray) (out : Nat) :
    PastReset (createCq s cmd out).1.nic := by
  cases tx : (field cmd 5 1 == 2) <;>
    simp only [createCq,Id.run,pure,bind,tx,Bool.false_eq_true,ite_false,ite_true]
  all_goals
    repeat' first
      | exact h
      | exact ⟨h.1,h.2.1,fun _ => rfl⟩
      | simp only [RunService.field_nic]
      | split

private theorem create_sq (h : PastReset s.nic) (cmd : ByteArray) (out : Nat) :
    PastReset (createSq s cmd out).1.nic := by
  cases tx : (field cmd 4 1 == 0x20) <;>
    simp only [createSq,Id.run,pure,tx,queue,Bool.false_eq_true,ite_false,ite_true]
  · repeat' first | exact h | simp only [RunService.field_nic] | split
  split
  · exact h
  split
  · exact h
  split
  · rename_i q eq
    have live := h.2.2 (by rw [eq]; intro h; contradiction)
    repeat' first
      | exact h
      | exact ⟨h.1,h.2.1,fun _ => live⟩
      | simp only [RunService.field_nic]
      | split
  · exact h

private theorem destroy_sq (h : PastReset s.nic) (cmd : ByteArray) :
    PastReset (destroySq s cmd).1.nic := by
  cases tx : (field cmd 6 1 / 32 == 1) <;>
    simp only [destroySq,Id.run,pure,tx,queue,Bool.false_eq_true,ite_false,ite_true]
  · repeat' first | exact h | split
  split
  · exact h
  split
  · rename_i q eq
    have live := h.2.2 (by rw [eq]; intro h; contradiction)
    split
    · exact h
    · exact ⟨h.1,h.2.1,fun _ => live⟩
  · exact h

private theorem destroy_cq (h : PastReset s.nic) (cmd : ByteArray) :
    PastReset (destroyCq s cmd).1.nic := by
  simp only [destroyCq,Id.run,pure]
  split
  · rename_i q eq
    have live := h.2.2 (by rw [eq]; intro h; contradiction)
    repeat' first
      | exact h
      | exact ⟨h.1,h.2.1,fun _ => live⟩
      | exact ⟨h.1,h.2.1,fun bad => (bad rfl).elim⟩
      | split
  · repeat' first | exact h | split

private theorem command (h : PastReset s.nic) (cmd : ByteArray) (out : Nat) :
    PastReset (adminCommand s cmd out).1.nic := by
  simp only [adminCommand]
  split
  · exact h.create_sq cmd out
  · exact h.destroy_sq cmd
  · exact h.create_cq cmd out
  · exact h.destroy_cq cmd
  all_goals
    repeat' first
      | exact h
      | exact ⟨h.1,fun eq => beq_iff_eq.mpr eq,h.2.2⟩
      | simp only [RunService.field_nic,RunService.bytes_nic,words]
      | split

private theorem one (h : PastReset s.nic) (i : Ena.Input) (aq acq depth cdepth : Nat) :
    Upon (fun t : Kernel.Proofs.Checked.Ena.Step cfg m => PastReset t.nic) (adminOne i aq acq depth cdepth s) := by
  simp only [adminOne]
  apply Upon.checked
  intro _
  apply Upon.input
  intro cmd _
  apply Upon.some
  let out := ringEntry acq cdepth 64 s.nic.adminHead
  have prior : PastReset (putField s (out + 4) 60 0).nic := by
    rw [RunService.field_nic]
    exact h
  have run := prior.command cmd out
  repeat' first | exact h | exact prior | exact run | simp only [RunService.field_nic] | split
  all_goals
    simp only [withCtrl,RunService.field_nic]
    exact h

theorem notify (h : PastReset s.nic) (i : Ena.Input) (tail : Nat) :
    PastReset (adminNotify i s tail).nic := by
  simp only [adminNotify,Id.run,pure]
  split
  · exact h
  split
  · exact h
  split
  · exact Upon.loop (P := fun t : Kernel.Proofs.Checked.Ena.Step cfg m => PastReset t.nic)
      (fun _ ht => ht.one i _ _ _ _) h _
  · exact h

end PastReset

end Kernel.Proofs.Direct.DmaRun
