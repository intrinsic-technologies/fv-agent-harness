import Kernel.Proofs.FlowCertAdminHandle
import Kernel.Proofs.FlowCertAwait

namespace Kernel.Proofs.Direct.FlowCert
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open NicAdmin
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {cfg : Ena.Config} {m : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m} {d : Ena.Device}
  {w : InitialWorld} {b c : PlatformState} {e : PlatformEnv} {o : StepObs}

theorem AwaitAttributes.before (h : AwaitAttributes (armAdmin d 2)) : Early d :=
  ⟨h.early.read,h.early.tx,h.early.rx,h.early.tail,h.early.pending,h.early.pool,
   h.early.credit,h.early.openAQ,h.early.extra,h.early.fresh,h.early.configured,
   h.early.empty,h.early.host⟩

theorem adminSignal (step : Kernel.Proofs.Checked.Platform.step e b = .next c o) (retired : retiredMemory e b = some m)
    (event : o.mmioWrites = [⟨Reg.aqDb,2⟩]) (dma : b.nic.cfg.dma = c6iMetalLayout.nicDma)
    (mac : b.nic.cfg.mac = w.deviceMac) (regs : NicBar.AdminRegs b.nic.cfg m)
    (bytes : AqBytes m 1 (wire 1 attributeBytesArray))
    (idle : b.nic.dev.resetting = false) (free : b.nic.dev.ctrl.adminTail = none)
    (h : AwaitAttributes (armAdmin b.nic.dev 2)) :
    let i := e.nicInput b.stepNum
    c.nic.dev = afterAttributes (armAdmin b.nic.dev 2) i ∧ RunMac.Silent b c o ∧
      Service.Shadow.Rearmed c.nic.cfg c.nic.dev c.cpu.external ∧
      (i.adminReady = true → c.nic.dev.ctrl.failed = false → ReportedMac w c) := by
  let i := e.nicInput b.stepNum
  let a := handle (beginStep b.nic.cfg b.nic.dev m) ⟨Reg.aqDb,2⟩
  obtain ⟨nic,ar⟩ := adminHandle (beginStep b.nic.cfg b.nic.dev m) 2 idle free regs h.early.openAQ
  have armed : a.nic = armAdmin b.nic.dev 2 := nic
  have aq : AqBytes a.ram 1 (wire 1 attributeBytesArray) := by
    let s := beginStep b.nic.cfg b.nic.dev m
    have same := adminCapture s 2 idle free h.early.openAQ
    rw [show a = _ from same]
    apply bytes.frame (by decide)
    apply (NicBar.control_write s sentinel.toNat (off := Reg.aqDb)
      (by unfold NicBar.OtherWord; decide)).mono
    intro p hp
    refine .inr (.inl ?_)
    unfold Window enaAqBase enaDmaBase at hp
    unfold Window
    omega
  have ctrl : (serviceControl (o.mmioWrites.foldl handle
      (beginStep b.nic.cfg b.nic.dev m)) i).nic = afterAttributes (armAdmin b.nic.dev 2) i := by
    rw [event,List.foldl_cons,List.foldl_nil]
    exact (AwaitAttributes.control (s := a) (armed.symm ▸ h) i dma ar aq).trans
      (congrArg (fun d => afterAttributes d i) armed)
  have safe : ∀ ev ∈ o.mmioWrites, ev.offset ≠ Reg.txSqDb ∧ ev.offset ≠ Reg.rxSqDb := by
    rw [event]
    intro ev hit
    obtain rfl := List.mem_singleton.mp hit
    decide
  obtain ⟨dev,_,silent,rearmed⟩ := after_control step retired safe (ctrl.symm ▸ h.quiet i)
  have result := dev.trans ctrl
  refine ⟨result,silent ⟨h.early.tx,h.early.rx⟩,rearmed,?_⟩
  intro now clean
  have head : b.nic.dev.adminHead = 1 := h.head
  exact reported_step step dma mac h.before (.inl free)
    (.inr ⟨2,event,by rw [head]; rfl⟩)
    (.inr ⟨m,retired,regs,by rw [head]; exact bytes⟩) head
    (congrArg Ena.Device.adminHead result |>.trans (afterAttributes_head now _)) clean

end Kernel.Proofs.Direct.FlowCert
