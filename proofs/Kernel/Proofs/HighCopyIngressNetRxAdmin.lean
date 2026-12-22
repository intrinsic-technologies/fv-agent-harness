import Kernel.Proofs.RunServiceRetire
import Kernel.Proofs.DmaRunQuietIo
import Kernel.Proofs.DmaRunAsyncFrame
import Kernel.Proofs.DmaRunSpan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.RunService (QuietDevice Between)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 420000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k j l h : Nat} {o : StepObs} {t : BusCpu}

omit [Kernel.Proofs.NetworkConfig] in
theorem rxAdminSilent (old : x.nic.dev.adminHead = 11 ∧ x.nic.dev.ctrl.failed = false)
    (a : QuietDevice x.nic.dev) (_dma : x.nic.cfg.dma = c6iMetalLayout.nicDma)
    (edge : Edge e sig k x y o) (empty : o.mmioWrites = []) :
    y.nic.dev.adminHead = 11 ∧ y.nic.dev.ctrl.failed = false := by
  obtain ⟨t,_,rfl,rfl⟩ := retired_iff.mp edge
  let u := raiseSignal (sig k) x
  let input := e.nicInput u.stepNum
  let io := Kernel.Proofs.Checked.Ena.applyBar0Writes u.nic.cfg u.nic.dev t.external.ram input
  have same : u.nic = x.nic := (raised_fields _ _).1
  have pre : QuietDevice u.nic.dev := by rw [same]; exact a
  obtain ⟨_,d,kind,kept⟩ :=
    DmaRun.quiet_io u.nic.cfg u.nic.dev t.external.ram input empty (.inl pre.groups) pre.toBootIdle
  have async := DmaRun.async_frame u.nic.cfg io.nic io.ram (e.rxFrames u.stepNum) input
  have steady : d.adminHead = 11 ∧ d.ctrl.failed = false := by
    have h : u.nic.dev.adminHead = 11 ∧ u.nic.dev.ctrl.failed = false := by rw [same]; exact old
    rcases kind with rfl | ⟨up,_,rfl⟩ <;> exact h
  exact ⟨(congrArg Ena.Device.adminHead (kept.trans async).same).trans steady.1,
    (congrArg (fun v => v.ctrl.failed) (kept.trans async).same).trans steady.2⟩

theorem rxAdminSpan (hb : Booted pin w e b)
    (before : Between e sig b h j (traceWith e sig b j))
    (ret : UserRun.Retired w e sig j (traceWith e sig b j) 0 t)
    (cov : CoveredPrefix e sig b (j+1))
    (clean : (traceWith e sig b j).nic.dev.adminHead = 11 ∧
      (traceWith e sig b j).nic.dev.ctrl.failed = false)
    (data : Span e sig DmaRun.KernelData (j+1) (traceWith e sig b (j+1)) l y) :
    y.nic.dev.adminHead = 11 ∧ y.nic.dev.ctrl.failed = false := by
  have post := before.retire hb ret
  have first : (traceWith e sig b (j+1)).nic.dev.adminHead = 11 ∧
      (traceWith e sig b (j+1)).nic.dev.ctrl.failed = false := by
    rw [post.actual]
    exact rxAdminSilent clean before.device before.dma ret.step.retire
      (UserRun.mmio_empty (e := e) hb.1 before.armed.events ret.writes)
  have view := (post.idle.through hb rfl cov data).2
  exact ⟨(congrArg Ena.Device.adminHead view).trans first.1,
    (congrArg (fun d => d.ctrl.failed) view).trans first.2⟩

end Kernel.Proofs.Direct.SlotModel.NetRow
