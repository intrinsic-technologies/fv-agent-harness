import Kernel.Proofs.NicExecNoBuffers
import Kernel.Proofs.RunIngressCoverage

namespace Kernel.Proofs.Direct.NicExec
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open NicBar (ConfigBytes AdminRegs AenqRegs)
open RunIngress (BootFrameAt BootFrame ServiceInputs)
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {cfg : Ena.Config} {m : Ram} {d : Ena.Device}
  {e : PlatformEnv} {sig : SignalSchedule} {x y : PlatformState}
  {k j : Nat} {o : StepObs} {P : Check}

theorem Admin.Inactive.inputs (idle : Admin.Inactive d) (i : Ena.Input)
    (events : Admin.CommandEvents (barEvents cfg m))
    (admin : AdminRegs cfg m) (aenq : AenqRegs cfg m) :
    DmaRun.PrepareTargets cfg d m i ∧ ServiceInputs cfg d m i := by
  let s := DmaRun.captureStep cfg d m
  let a := serviceControl s i
  let r := prepareService cfg d m i (barEvents cfg m)
  have cap : Admin.BeforeIo d s := idle.capture events
  have frame : Frame ConfigBytes m s.ram := EgressRun.capture_config d events.noReset
  have control := DmaRun.ControlTargets.registered s i cap.idle.read
    (admin.keep frame) (aenq.keep frame)
  have after : Admin.BeforeIo d a := cap.control i
  have rx : DmaRun.RxCqTarget a.nic := by
    intro c q pending _
    rw [after.idle.receive] at pending
    contradiction
  have prepared : Admin.BeforeIo d r :=
    after.same (Admin.prepared_device cfg d m i after.idle)
  refine ⟨⟨control,rx⟩,?_,?_,rx,?_,RxPost.Targets.empty (idle.io events i).idle.pool⟩
  · exact fun ev hit loc => False.elim (events.noRx ev hit loc)
  · exact fun _ _ => RunIngress.AqLayout.of_regs (admin.keep frame)
  · exact fun _ => EgressRun.ReadsTx.idle prepared.idle.tail prepared.idle.pending

theorem NoBuffers.inputs (h : NoBuffers x) (step : Edge e sig k x y o)
    (guard : CommandEdge e sig k x y o) : BootFrameAt e (raiseSignal (sig k) x) := by
  obtain ⟨t,bus,rfl,rfl⟩ := retired_iff.mp step
  have cpu := guard.registers.cpu bus.ram
  have events : Admin.CommandEvents (barEvents (raiseSignal (sig k) x).nic.cfg t.external.ram) :=
    guard.events
  rw [(raised_fields (sig k) x).1] at events
  obtain ⟨prepare,service⟩ := h.idle.inputs (e.nicInput x.stepNum) events
    (h.admin.keep cpu) (h.aenq.keep cpu)
  exact .of_raised bus prepare service

end Kernel.Proofs.Direct.NicExec
