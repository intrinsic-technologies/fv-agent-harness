import Kernel.Proofs.RunServiceFields
import Kernel.Proofs.ServiceTailStage

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena
open scoped Service
open Service.Shadow (Upon)
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {cfg : Ena.Config} {m : Ram}

private theorem words_nic (t : Kernel.Proofs.Checked.Ena.Step cfg m) (a : Nat) (ws : List Nat) :
    (putWords t a ws).nic = t.nic := by
  unfold putWords
  apply List.foldlRecOn (motive := fun u : Kernel.Proofs.Checked.Ena.Step cfg m => u.nic = t.nic) _ _ rfl
  intro u ih _ _
  exact (RunService.field_nic u _ _ _ _).trans ih

private theorem queue_tail (s : Kernel.Proofs.Checked.Ena.Step cfg m) (tx : Bool) (q : IoQueue) :
    (withQueue s tx q).nic.ctrl.adminTail = s.nic.ctrl.adminTail := by
  cases tx <;> rfl

private theorem queue_read (s : Kernel.Proofs.Checked.Ena.Step cfg m) (tx : Bool) (q : IoQueue) :
    (withQueue s tx q).nic.ctrl.readRequest = s.nic.ctrl.readRequest := by
  cases tx <;> rfl

private theorem create_cq_requests (s : Kernel.Proofs.Checked.Ena.Step cfg m) (cmd : ByteArray) (out : Nat) :
    (createCq s cmd out).1.nic.ctrl.adminTail = s.nic.ctrl.adminTail ∧
    (createCq s cmd out).1.nic.ctrl.readRequest = s.nic.ctrl.readRequest := by
  simp only [createCq,Id.run,pure,bind]
  constructor <;> repeat' first
    | rfl
    | simp only [RunService.field_nic,queue_tail,queue_read]
    | split

private theorem create_sq_requests (s : Kernel.Proofs.Checked.Ena.Step cfg m) (cmd : ByteArray) (out : Nat) :
    (createSq s cmd out).1.nic.ctrl.adminTail = s.nic.ctrl.adminTail ∧
    (createSq s cmd out).1.nic.ctrl.readRequest = s.nic.ctrl.readRequest := by
  simp only [createSq,Id.run,pure]
  constructor <;> repeat' first
    | rfl
    | simp only [RunService.field_nic,queue_tail,queue_read]
    | split

private theorem destroy_sq_requests (s : Kernel.Proofs.Checked.Ena.Step cfg m) (cmd : ByteArray) :
    (destroySq s cmd).1.nic.ctrl.adminTail = s.nic.ctrl.adminTail ∧
    (destroySq s cmd).1.nic.ctrl.readRequest = s.nic.ctrl.readRequest := by
  simp only [destroySq,Id.run,pure]
  constructor <;> repeat' first | rfl | rw [queue_tail] | rw [queue_read] | split

private theorem destroy_cq_requests (s : Kernel.Proofs.Checked.Ena.Step cfg m) (cmd : ByteArray) :
    (destroyCq s cmd).1.nic.ctrl.adminTail = s.nic.ctrl.adminTail ∧
    (destroyCq s cmd).1.nic.ctrl.readRequest = s.nic.ctrl.readRequest := by
  simp only [destroyCq,Id.run,pure]
  constructor <;> repeat' first | rfl | split

private theorem command_requests (s : Kernel.Proofs.Checked.Ena.Step cfg m) (cmd : ByteArray) (out : Nat) :
    (adminCommand s cmd out).1.nic.ctrl.adminTail = s.nic.ctrl.adminTail ∧
    (adminCommand s cmd out).1.nic.ctrl.readRequest = s.nic.ctrl.readRequest := by
  simp only [adminCommand]
  split
  · exact create_sq_requests s cmd out
  · exact destroy_sq_requests s cmd
  · exact create_cq_requests s cmd out
  · exact destroy_cq_requests s cmd
  all_goals
    constructor <;> repeat' first
      | rfl
      | simp only [RunService.field_nic,RunService.bytes_nic,words_nic]
      | split

theorem command_tail (s : Kernel.Proofs.Checked.Ena.Step cfg m) (cmd : ByteArray) (out : Nat) :
    (adminCommand s cmd out).1.nic.ctrl.adminTail = s.nic.ctrl.adminTail :=
  (command_requests s cmd out).1

private theorem command_read (s : Kernel.Proofs.Checked.Ena.Step cfg m) (cmd : ByteArray) (out : Nat) :
    (adminCommand s cmd out).1.nic.ctrl.readRequest = s.nic.ctrl.readRequest :=
  (command_requests s cmd out).2

private theorem one_requests (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (aq acq depth cdepth : Nat) :
    Upon (fun t : Kernel.Proofs.Checked.Ena.Step cfg m => t.nic.ctrl.adminTail = s.nic.ctrl.adminTail ∧
    t.nic.ctrl.readRequest = s.nic.ctrl.readRequest)
      (adminOne i aq acq depth cdepth s) := by
  simp only [adminOne]
  apply Upon.checked
  intro _
  apply Upon.input
  intro cmd _
  apply Upon.some
  constructor <;> repeat' first
    | rfl
    | simp only [RunService.field_nic,command_tail,command_read,withCtrl]
    | split

theorem admin_tail (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (tail : Nat) :
    (adminNotify i s tail).nic.ctrl.adminTail = s.nic.ctrl.adminTail := by
  simp only [adminNotify,Id.run,pure]
  split
  · rfl
  split
  · rfl
  split
  · refine Upon.loop (P := fun t : Kernel.Proofs.Checked.Ena.Step cfg m =>
      t.nic.ctrl.adminTail = s.nic.ctrl.adminTail) ?_ rfl _
    intro t ht
    exact (one_requests t i _ _ _ _).mono fun _ eq => eq.1.trans ht
  · rfl

theorem admin_read (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (tail : Nat) :
    (adminNotify i s tail).nic.ctrl.readRequest = s.nic.ctrl.readRequest := by
  simp only [adminNotify,Id.run,pure]
  split
  · rfl
  split
  · rfl
  split
  · refine Upon.loop (P := fun t : Kernel.Proofs.Checked.Ena.Step cfg m =>
      t.nic.ctrl.readRequest = s.nic.ctrl.readRequest) ?_ rfl _
    intro t ht
    exact (one_requests t i _ _ _ _).mono fun _ eq => eq.2.trans ht
  · rfl

end Kernel.Proofs.Direct.DmaRun
