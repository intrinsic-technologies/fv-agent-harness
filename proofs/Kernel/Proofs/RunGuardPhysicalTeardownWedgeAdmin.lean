import Kernel.Proofs.RunServiceFields
import Kernel.Proofs.ServiceTailStage

namespace Kernel.Proofs.Direct.RunGuardPhysicalTeardown
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena
open scoped Service
open Service.Shadow (Upon)
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {cfg : Ena.Config} {m : Ram} {d : Ena.Device} {s : Kernel.Proofs.Checked.Ena.Step cfg m}

def ClosedCq (queue : Option IoQueue) : Prop :=
  ∃ q, queue = some q ∧ q.cqLive = false

def WedgeSafe (d : Ena.Device) : Prop :=
  d.ctrl.wedged = false ∨ ClosedCq d.tx ∨ ClosedCq d.rx

theorem WedgeSafe.openAQ (safe : WedgeSafe d)
    {tx rx : IoQueue} (txq : d.tx = some tx) (txLive : tx.cqLive = true)
    (rxq : d.rx = some rx) (rxLive : rx.cqLive = true) : d.ctrl.wedged = false := by
  rcases safe with ok | ⟨q,eq,off⟩ | ⟨q,eq,off⟩
  · exact ok
  · rw [Option.some.inj (eq.symm.trans txq),txLive] at off
    contradiction
  · rw [Option.some.inj (eq.symm.trans rxq),rxLive] at off
    contradiction

namespace WedgeSafe

private theorem words (t : Kernel.Proofs.Checked.Ena.Step cfg m) (a : Nat) (ws : List Nat) :
    (putWords t a ws).nic = t.nic := by
  unfold putWords
  apply List.foldlRecOn (motive := fun u : Kernel.Proofs.Checked.Ena.Step cfg m => u.nic = t.nic) _ _ rfl
  intro u ih _ _
  exact (RunService.field_nic u _ _ _ _).trans ih

private theorem queue (t : Kernel.Proofs.Checked.Ena.Step cfg m) (tx : Bool) (q : IoQueue) :
    (withQueue t tx q).nic.ctrl.wedged = t.nic.ctrl.wedged := by
  cases tx <;> rfl

private theorem create_cq (s : Kernel.Proofs.Checked.Ena.Step cfg m) (cmd : ByteArray) (out : Nat) :
    (createCq s cmd out).1.nic.ctrl.wedged = s.nic.ctrl.wedged := by
  simp only [createCq,Id.run,pure,bind]
  repeat' first | rfl | simp only [RunService.field_nic,queue] | split

private theorem create_sq (s : Kernel.Proofs.Checked.Ena.Step cfg m) (cmd : ByteArray) (out : Nat) :
    (createSq s cmd out).1.nic.ctrl.wedged = s.nic.ctrl.wedged := by
  simp only [createSq,Id.run,pure]
  repeat' first | rfl | simp only [RunService.field_nic,queue] | split

private theorem destroy_sq (s : Kernel.Proofs.Checked.Ena.Step cfg m) (cmd : ByteArray) :
    (destroySq s cmd).1.nic.ctrl.wedged = s.nic.ctrl.wedged := by
  simp only [destroySq,Id.run,pure]
  repeat' first | rfl | rw [queue] | split

private theorem destroy_cq (s : Kernel.Proofs.Checked.Ena.Step cfg m) (cmd : ByteArray)
    (ok : s.nic.ctrl.wedged = false) : WedgeSafe (destroyCq s cmd).1.nic := by
  simp only [destroyCq,Id.run,pure]
  repeat' first
    | exact .inl ok
    | exact .inr (.inl ⟨_,rfl,rfl⟩)
    | exact .inr (.inr ⟨_,rfl,rfl⟩)
    | split

private theorem command (s : Kernel.Proofs.Checked.Ena.Step cfg m) (cmd : ByteArray) (out : Nat)
    (ok : s.nic.ctrl.wedged = false) : WedgeSafe (adminCommand s cmd out).1.nic := by
  simp only [adminCommand]
  split
  · exact .inl ((create_sq s cmd out).trans ok)
  · exact .inl ((destroy_sq s cmd).trans ok)
  · exact .inl ((create_cq s cmd out).trans ok)
  · exact destroy_cq s cmd ok
  all_goals
    repeat' first
      | exact .inl ok
      | simp only [RunService.field_nic,RunService.bytes_nic,words]
      | split

private theorem one (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (aq acq depth cdepth : Nat) :
    Upon (fun t : Kernel.Proofs.Checked.Ena.Step cfg m => WedgeSafe t.nic) (adminOne i aq acq depth cdepth s) := by
  simp only [adminOne]
  apply Upon.checked
  intro openAQ
  have ok : s.nic.ctrl.wedged = false := by simpa using openAQ
  apply Upon.input
  intro cmd _
  apply Upon.some
  let out := ringEntry acq cdepth 64 s.nic.adminHead
  have active := command (putField s (out + 4) 60 0) cmd out
    (by rw [RunService.field_nic]; exact ok)
  repeat' first
    | exact .inl ok
    | exact active
    | simp only [RunService.field_nic]
    | split

theorem notify (h : WedgeSafe s.nic) (i : Ena.Input) (tail : Nat) :
    WedgeSafe (adminNotify i s tail).nic := by
  simp only [adminNotify,Id.run,pure]
  split
  · exact h
  split
  · exact h
  split
  · exact Upon.loop (P := fun t : Kernel.Proofs.Checked.Ena.Step cfg m => WedgeSafe t.nic)
      (fun t _ => one t i _ _ _ _) h _
  · exact h

end WedgeSafe

end Kernel.Proofs.Direct.RunGuardPhysicalTeardown
