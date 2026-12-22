import Kernel.Proofs.DmaRunFinish
import Kernel.Proofs.RunServiceFields

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {cfg : Ena.Config} {m : Ram}

theorem send_effect (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) :
    let t := NicBar.sendEvent s i
    t.nic = s.nic ∨ ∃ up, s.nic.ctrl.pendingEvents ≠ [] ∧ t.nic = drained s.nic up := by
  dsimp only [NicBar.sendEvent]
  split
  · rename_i data rest pending
    split
    · refine .inr ⟨NicBar.eventLink ⟨data⟩ s.nic.ctrl.link,by simp [pending],?_⟩
      simp only [withCtrl,RunService.field_nic,RunService.bytes_nic,drained,pending]
      rfl
    · exact .inl rfl
  · exact .inl rfl

theorem quiet_control (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input)
    (read : s.nic.ctrl.readRequest = none) (admin : s.nic.ctrl.adminTail = none)
    (no : s.nic.ctrl.groups = 0 ∨ s.nic.ctrl.aenqConfigured = false) :
    let t := serviceControl s i
    t.nic = s.nic ∨ ∃ up, s.nic.ctrl.pendingEvents ≠ [] ∧ t.nic = drained s.nic up := by
  have rd : NicBar.readPhase s i = s := by simp only [NicBar.readPhase,read]
  have aq : NicBar.adminPhase s i = s := by simp only [NicBar.adminPhase,admin]
  rw [NicBar.control_split,rd,aq,NicBar.eventSuffix,NicBar.offerEvent_disabled _ _ no]
  exact send_effect s i

theorem quiet_io (cfg : Ena.Config) (d : Ena.Device) (m : Ram) (i : Ena.Input)
    (quiet : barEvents cfg m = []) (no : d.ctrl.groups = 0 ∨ d.ctrl.aenqConfigured = false)
    (idle : BootIdle d) :
    let out := applyBar0Writes cfg d m i
    BootIdle out.nic ∧ ∃ z, (z = d ∨ ∃ up, d.ctrl.pendingEvents ≠ [] ∧ z = drained d up) ∧
      RxFrame z out.nic := by
  let s := beginStep cfg d m
  let ctl := serviceControl s i
  let rx := finishRx ctl i
  let offs := [Reg.ver,Reg.ctrlVer,Reg.caps,Reg.devSts,Reg.acqTail]
  let r := offs.foldl Service.Shadow.repair rx
  have phase := quiet_control s i idle.read idle.admin no
  have front : BootIdle ctl.nic := by
    change BootIdle (serviceControl s i).nic
    rcases phase with eq | ⟨up,_,eq⟩
    · rw [eq]
      exact idle
    · rw [eq]
      exact ⟨idle.read,idle.admin,idle.tail,idle.pending⟩
  have same : r.nic = rx.nic := (repaired rx offs).1
  have after : RxFrame ctl.nic r.nic := by rw [same]; exact (finish_receive ctl i).dev
  have clean := front.frame after
  have unchanged : serviceTx r i = r := by
    simp only [serviceTx,clean.tail,completeTx,clean.pending]
  dsimp only [applyBar0Writes]
  rw [quiet]
  change BootIdle (serviceTx r i).nic ∧ ∃ z,
    (z = d ∨ ∃ up, d.ctrl.pendingEvents ≠ [] ∧ z = drained d up) ∧ RxFrame z (serviceTx r i).nic
  rw [unchanged]
  exact ⟨clean,ctl.nic,phase,after⟩

end Kernel.Proofs.Direct.DmaRun
