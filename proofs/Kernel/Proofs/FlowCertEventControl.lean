import Kernel.Proofs.DmaRunEventWrites
import Kernel.Proofs.NicBarEventRing
import Kernel.Proofs.RunServiceFields

namespace Kernel.Proofs.Direct.FlowCert
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open NicBar (readPhase offerEvent sendEvent eventSuffix EventPage AenqRegs)
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {cfg : Ena.Config} {m : Ram}

theorem eventSuffix_nic (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) :
    let u := eventSuffix s i
    u.nic = {s.nic with ctrl := {s.nic.ctrl with
      pendingEvents := u.nic.ctrl.pendingEvents, produced := u.nic.ctrl.produced,
      link := u.nic.ctrl.link}} := by
  have send (a : Kernel.Proofs.Checked.Ena.Step cfg m) :
      let t := sendEvent a i
      t.nic = {a.nic with ctrl := {a.nic.ctrl with
        pendingEvents := t.nic.ctrl.pendingEvents, produced := t.nic.ctrl.produced,
        link := t.nic.ctrl.link}} := by
    dsimp only [sendEvent]
    split
    · split
      · simp only [withCtrl,RunService.field_nic,RunService.bytes_nic]
      · rfl
    · rfl
  have offer (z : Ena.Device) :
      let a := offerEvent s i
      {a.nic with ctrl := {a.nic.ctrl with
        pendingEvents := z.ctrl.pendingEvents, produced := z.ctrl.produced, link := z.ctrl.link}} =
      {s.nic with ctrl := {s.nic.ctrl with
        pendingEvents := z.ctrl.pendingEvents, produced := z.ctrl.produced, link := z.ctrl.link}} := by
    dsimp only [offerEvent]
    split
    · split
      · split <;> rfl
      · rfl
    · rfl
  exact (send (offerEvent s i)).trans (offer (eventSuffix s i).nic)

theorem idleControl (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (idle : DmaRun.BootIdle s.nic) (aenq : AenqRegs cfg s.ram) :
    let u := serviceControl s i
    u.nic = {s.nic with ctrl := {s.nic.ctrl with
      pendingEvents := u.nic.ctrl.pendingEvents, produced := u.nic.ctrl.produced,
      link := u.nic.ctrl.link}} ∧ Frame (fun p => ¬ EventPage p) s.ram u.ram := by
  have read : readPhase s i = s := by simp only [readPhase,idle.read]
  have admin : NicBar.adminPhase s i = s := by simp only [NicBar.adminPhase,idle.admin]
  rw [NicBar.control_split,read,admin]
  refine ⟨eventSuffix_nic s i, (DmaRun.eventSuffix_writes s i dma aenq).frame ?_⟩
  intro p hit away
  apply away
  unfold EventPage Window
  omega

end Kernel.Proofs.Direct.FlowCert
