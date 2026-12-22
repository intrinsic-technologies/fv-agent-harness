import Kernel.Proofs.FlowCertCompletion
import Kernel.Proofs.NicAdminService
import Kernel.Proofs.NicAdminReadService

namespace Kernel.Proofs.Direct.FlowCert
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open NicAdmin
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

structure AwaitAttributes (d : Ena.Device) : Prop where
  early : Early d
  idle : d.ctrl.pendingRx = none
  head : d.adminHead = 1
  ready : d.resetFinished = true
  ok : d.ctrl.failed = false
  host : d.ctrl.hostSet = true
  tail : d.ctrl.adminTail = some 2

def afterAttributes (d : Ena.Device) (i : Ena.Input) : Ena.Device :=
  if i.adminReady then completedDevice {d with ctrl := {d.ctrl with adminTail := none}} i 2
  else d

variable {cfg : Ena.Config} {m : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m} {d : Ena.Device}
  {w : InitialWorld} {b c : PlatformState} {e : PlatformEnv} {o : StepObs}

theorem AwaitAttributes.quiet (h : AwaitAttributes d) (i : Ena.Input) :
    NoTraffic (afterAttributes d i) := by
  unfold afterAttributes completedDevice
  repeat' split
  all_goals exact ⟨h.early.tx,h.early.rx,h.early.pool,h.early.tail,h.early.pending,h.idle⟩

theorem afterAttributes_head {i : Ena.Input} (now : i.adminReady = true) (d : Ena.Device) :
    (afterAttributes d i).adminHead = 2 := by
  rw [afterAttributes,ite_eq_left now]
  rfl

theorem eventSuffix_zero (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (zero : s.nic.ctrl.credits = 0) :
    NicBar.eventSuffix s i = s := by
  have skip : NicBar.offerEvent s i = s := by
    unfold NicBar.offerEvent
    cases i.event <;> simp [zero]
  rw [NicBar.eventSuffix,skip]
  dsimp only [NicBar.sendEvent]
  split
  · simp [zero]
  · rfl

theorem AwaitAttributes.control (h : AwaitAttributes s.nic) (i : Ena.Input)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (regs : NicBar.AdminRegs cfg s.ram)
    (bytes : AqBytes s.ram 1 (wire 1 attributeBytesArray)) :
    (serviceControl s i).nic = afterAttributes s.nic i := by
  let a := withCtrl s {s.nic.ctrl with adminTail := none}
  have notify : (adminNotify i a 2).nic = completedDevice a.nic i 2 :=
    (attributesNotify a i dma regs h.head h.ready h.ok h.host h.early.openAQ bytes).1
  have credit : (adminNotify i a 2).nic.ctrl.credits = 0 := by
    rw [notify]
    unfold completedDevice
    split <;> exact h.early.credit
  have read : NicBar.readPhase s i = s := by simp only [NicBar.readPhase,h.early.read]
  rw [NicBar.control_split,read]
  simp only [NicBar.adminPhase,h.tail,afterAttributes]
  split
  · exact (congrArg Kernel.Proofs.Checked.Ena.Step.nic (eventSuffix_zero _ i credit)).trans notify
  · exact congrArg Kernel.Proofs.Checked.Ena.Step.nic (eventSuffix_zero _ i h.early.credit)

theorem AwaitAttributes.poll (h : AwaitAttributes b.nic.dev)
    (step : Kernel.Proofs.Checked.Platform.step e b = .next c o) (retired : retiredMemory e b = some m)
    (none : o.mmioWrites = []) (dma : b.nic.cfg.dma = c6iMetalLayout.nicDma)
    (mac : b.nic.cfg.mac = w.deviceMac) (regs : NicBar.AdminRegs b.nic.cfg m)
    (bytes : AqBytes m 1 (wire 1 attributeBytesArray)) :
    let i := e.nicInput b.stepNum
    c.nic.dev = afterAttributes b.nic.dev i ∧ RunMac.Silent b c o ∧
      Service.Shadow.Rearmed c.nic.cfg c.nic.dev c.cpu.external ∧
      (i.adminReady = true → c.nic.dev.ctrl.failed = false → ReportedMac w c) := by
  let i := e.nicInput b.stepNum
  have ctrl : (serviceControl (o.mmioWrites.foldl handle
      (beginStep b.nic.cfg b.nic.dev m)) i).nic = afterAttributes b.nic.dev i := by
    rw [none,List.foldl_nil]
    exact AwaitAttributes.control (s := beginStep b.nic.cfg b.nic.dev m) h i dma regs bytes
  have safe : ∀ ev ∈ o.mmioWrites, ev.offset ≠ Reg.txSqDb ∧ ev.offset ≠ Reg.rxSqDb := by simp [none]
  obtain ⟨dev,_,silent,armed⟩ := after_control step retired safe (ctrl.symm ▸ h.quiet i)
  have result := dev.trans ctrl
  refine ⟨result,silent ⟨h.early.tx,h.early.rx⟩,armed,?_⟩
  intro now clean
  exact reported_step step dma mac h.early (.inr (by rw [h.head,h.tail])) (.inl none)
    (.inr ⟨m,retired,regs,by rw [h.head]; exact bytes⟩) h.head
    (congrArg Ena.Device.adminHead result |>.trans (afterAttributes_head now _)) clean

end Kernel.Proofs.Direct.FlowCert
