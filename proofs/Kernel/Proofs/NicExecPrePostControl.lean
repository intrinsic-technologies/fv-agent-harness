import Kernel.Proofs.NicExecPrePostAdmin
import Kernel.Proofs.FlowCertEventControl
import Kernel.Proofs.EgressRunRegisters
import Kernel.Proofs.DmaRunCapture
import Kernel.Proofs.DmaRunControlWrites

namespace Kernel.Proofs.Direct.NicExec.Admin
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open NicBar (AdminRegs AenqRegs ConfigBytes readPhase adminPhase eventSuffix)
open DmaRun (captureStep WritesIn BarStore ControlStore)
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {cfg : Ena.Config} {m : Ram} {s t : Kernel.Proofs.Checked.Ena.Step cfg m} {d : Ena.Device}
  {es : List MmioWriteEvent}

def CommandEvents (es : List MmioWriteEvent) : Prop :=
  ∀ ev ∈ es, ev.offset = Reg.aqDb ∨ ev.offset = Reg.aenqHead

theorem CommandEvents.quiet (silent : es = []) : CommandEvents es := by
  simp [CommandEvents,silent]

theorem CommandEvents.noReset (events : CommandEvents es) :
    ∀ ev ∈ es, ev.offset ≠ Reg.devCtl := by
  intro ev mem
  rcases events ev mem with eq | eq <;> rw [eq] <;> decide

theorem CommandEvents.noRx (events : CommandEvents es) :
    ∀ ev ∈ es, ev.offset ≠ Reg.rxSqDb := by
  intro ev mem
  rcases events ev mem with eq | eq <;> rw [eq] <;> decide

theorem BeforeIo.same (h : BeforeIo d s) (eq : t.nic = s.nic) : BeforeIo d t :=
  ⟨eq.symm ▸ h.idle,fun b => by rw [eq]; exact h.backlog b⟩

private theorem BeforeIo.trigger (h : BeforeIo d s) (ev : MmioWriteEvent)
    (loc : ev.offset = Reg.aqDb ∨ ev.offset = Reg.aenqHead) :
    BeforeIo d (handle s ev) := by
  have arm : BeforeIo d (setReg s ev.offset sentinel.toNat) :=
    h.same (RunService.field_nic s _ 4 _ .other)
  have reset : (ev.offset == Reg.devCtl) = false := by
    rcases loc with eq | eq <;> rw [eq] <;> decide
  have read : (ev.offset == Reg.mmioRead) = false := by
    rcases loc with eq | eq <;> rw [eq] <;> decide
  simp only [handle,reset,read,Bool.false_eq_true,ite_false]
  split
  · exact arm
  split
  · split
    · exact ⟨⟨arm.idle.read,arm.idle.tail,arm.idle.pending,arm.idle.pool,arm.idle.receive⟩,arm.backlog⟩
    · exact arm
  · rename_i no
    have aenq := loc.resolve_left (fun eq => no (beq_iff_eq.mpr eq))
    rw [show (ev.offset == Reg.aenqHead) = true from beq_iff_eq.mpr aenq,ite_eq_left rfl]
    split
    · exact ⟨⟨arm.idle.read,arm.idle.tail,arm.idle.pending,arm.idle.pool,arm.idle.receive⟩,arm.backlog⟩
    · exact arm

theorem Inactive.capture (idle : Inactive d) (events : CommandEvents (barEvents cfg m)) :
    BeforeIo d (captureStep cfg d m) := by
  apply List.foldlRecOn (motive := BeforeIo d) _ _ (.start cfg m idle)
  exact fun _ h ev hit => h.trigger ev (events ev hit)

private theorem BeforeIo.phase (h : BeforeIo d s) (i : Ena.Input) :
    BeforeIo d (adminPhase s i) := by
  dsimp only [adminPhase]
  split
  · split
    · apply BeforeIo.admin
      exact ⟨⟨h.idle.read,h.idle.tail,h.idle.pending,h.idle.pool,h.idle.receive⟩,h.backlog⟩
    · exact h
  · exact h

theorem BeforeIo.control (h : BeforeIo d s) (i : Ena.Input) :
    BeforeIo d (serviceControl s i) := by
  have rd : readPhase s i = s := by simp only [readPhase,h.idle.read]
  rw [NicBar.control_split,rd]
  have a := h.phase i
  have eq := FlowCert.eventSuffix_nic (adminPhase s i) i
  constructor
  · rw [eq]
    exact ⟨a.idle.read,a.idle.tail,a.idle.pending,a.idle.pool,a.idle.receive⟩
  · rw [eq]
    exact a.backlog

private theorem repair_device (s : Kernel.Proofs.Checked.Ena.Step cfg m) (offs : List Nat) :
    (offs.foldl Service.Shadow.repair s).nic = s.nic := by
  apply List.foldlRecOn (motive := fun t : Kernel.Proofs.Checked.Ena.Step cfg m => t.nic = s.nic) _ _ rfl
  intro t h off _
  dsimp only [Service.Shadow.repair]
  split
  · exact h
  · exact (RunService.field_nic t _ 4 _ .other).trans h

theorem prepared_device (cfg : Ena.Config) (d : Ena.Device) (m : Ram) (i : Ena.Input) :
    let a := serviceControl (captureStep cfg d m) i
    Inactive a.nic → (prepareService cfg d m i (barEvents cfg m)).nic = a.nic := by
  intro a idle
  have eq : finishRx a i = a := by simp only [finishRx,idle.receive]
  exact (repair_device (finishRx a i)
    [Reg.ver,Reg.ctrlVer,Reg.caps,Reg.devSts,Reg.acqTail]).trans (congrArg Kernel.Proofs.Checked.Ena.Step.nic eq)

theorem Inactive.tx (idle : Inactive s.nic) (i : Ena.Input) : serviceTx s i = s := by
  simp only [serviceTx,idle.tail,completeTx,idle.pending]

theorem inactive_device (cfg : Ena.Config) (d : Ena.Device) (m : Ram) (i : Ena.Input) :
    let a := serviceControl (captureStep cfg d m) i
    Inactive a.nic → (applyBar0Writes cfg d m i).nic = a.nic := by
  intro a idle
  let r := prepareService cfg d m i (barEvents cfg m)
  have eq : r.nic = a.nic := prepared_device cfg d m i idle
  have ready : Inactive r.nic := eq.symm ▸ idle
  change (serviceTx r i).nic = a.nic
  rw [ready.tx i,eq]

theorem Inactive.io (idle : Inactive d) (events : CommandEvents (barEvents cfg m))
    (i : Ena.Input) : BeforeIo d (applyBar0Writes cfg d m i) := by
  have ctl := (idle.capture events).control i
  exact ctl.same (inactive_device cfg d m i ctl.idle)

theorem Inactive.writes (idle : Inactive d) (events : CommandEvents (barEvents cfg m))
    (i : Ena.Input) (dma : cfg.dma = c6iMetalLayout.nicDma) (admin : AdminRegs cfg m)
    (aenq : AenqRegs cfg m) :
    WritesIn (beginStep cfg d m) (applyBar0Writes cfg d m i)
      (fun a => BarStore a ∨ ControlStore a) := by
  let s := captureStep cfg d m
  let a := serviceControl s i
  let r := prepareService cfg d m i (barEvents cfg m)
  have frame : Frame ConfigBytes m s.ram := EgressRun.capture_config d events.noReset
  have cap := idle.capture events
  have targets := DmaRun.ControlTargets.registered s i cap.idle.read
    (admin.keep frame) (aenq.keep frame)
  have ctl : BeforeIo d a := cap.control i
  have rx : finishRx a i = a := by simp only [finishRx,ctl.idle.receive]
  have ready : BeforeIo d r := ctl.same (prepared_device cfg d m i ctl.idle)
  have repairs : WritesIn a r BarStore := by
    have w : WritesIn (finishRx a i) r BarStore := DmaRun.repair_writes _
    rw [rx] at w
    exact w
  let allowed := fun a => BarStore a ∨ ControlStore a
  have capWrites : WritesIn (beginStep cfg d m) s allowed :=
    (DmaRun.capture_writes cfg d m).mono (fun _ h => .inl h)
  have ctlWrites : WritesIn s a allowed :=
    (DmaRun.control_writes s i dma targets).mono (fun _ h => .inr h)
  have all : WritesIn (beginStep cfg d m) (serviceTx r i) allowed := by
    rw [ready.idle.tx i]
    exact capWrites.trans (ctlWrites.trans (repairs.mono fun _ h => .inl h))
  obtain ⟨ws,log,inside⟩ := all
  exact ⟨ws,log,inside⟩

end Kernel.Proofs.Direct.NicExec.Admin
