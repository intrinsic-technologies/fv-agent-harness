import Kernel.Proofs.RunServicePause
import Kernel.Proofs.DmaRunPollInputs
import Kernel.Proofs.SlotModelKernelPlan
import Kernel.Proofs.PlanHistory

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def OrdinaryCheck (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k x y o => SlotModel.Checked w e sig k x y o ∧ MacLog.Replays e (raiseSignal (sig k) x)

variable {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {b x y : PlatformState} {k j h : Nat} {o : StepObs} {t : BusCpu}

omit [Kernel.Proofs.NetworkConfig] in
theorem replay_aperture (edge : Edge e sig k x y o)
    (cpu : MacLog.Replays e (raiseSignal (sig k) x))
    (back : FlowCert.DmaBacked x.cpu.external) : FlowCert.DmaBacked y.cpu.external := by
  obtain ⟨r,ret,eq⟩ := cpu
  obtain ⟨u,step,_⟩ := retired_iff.mp edge
  intro p hp
  apply NicBar.servicePresent step edge
  unfold MacLog.Journal at eq
  rw [Option.some.inj (step.ram.symm.trans ret),eq,(raised_fields _ _).2.2.2.2.1]
  exact SlotModel.HighCert.replayBacking _ _ _ (back p hp)

namespace OrdinaryCheck

theorem ofKernel (a : SlotModel.KernelChecked w e sig k x y o) :
    OrdinaryCheck w e sig k x y o := ⟨a.checked,a.replays⟩

variable (a : OrdinaryCheck w e sig k x y o)
include a

theorem preserves : Preserves e sig k x y o := by
  rcases a.1 with irq | ⟨_,issue⟩
  · exact .interrupt irq a.2
  · exact .slot issue

theorem cpuInputs (step : BusStep e (raiseSignal (sig k) x) t) :
    Frame DmaRun.InputByte x.cpu.external t.external.ram := by
  rcases a.1 with irq | ⟨_,hit⟩
  · have replay : Replayed w e sig k x y o := ⟨irq,a.2⟩
    exact (replay.dma.bus step).mono DmaRun.input_dma
  obtain ⟨_,issue,_⟩ := hit.bus
  have fr := issue.frame
  rw [(raised_fields _ _).2.2.2.2.1] at fr
  rw [RunSecurity.bus_unique step issue.uniform.1]
  exact fr.mono fun p hp =>
    SlotModel.Workspace.device hit.before.world (.inl (DmaRun.input_dma p hp))

theorem inputs (edge : Edge e sig k x y o) (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma)
    (targets : ∀ {t}, BusStep e (raiseSignal (sig k) x) t →
      DmaRun.ServiceTargets (raiseSignal (sig k) x).nic.cfg (raiseSignal (sig k) x).nic.dev
        t.external.ram (e.nicInput (raiseSignal (sig k) x).stepNum)) :
    Frame DmaRun.InputByte x.cpu.external y.cpu.external := by
  obtain ⟨_,step,rfl,rfl⟩ := retired_iff.mp edge
  have cfg : (raiseSignal (sig k) x).nic.cfg.dma = c6iMetalLayout.nicDma := by
    rw [(raised_fields _ _).1,dma]
  exact (a.cpuInputs step).trans (DmaRun.service_inputs cfg (targets step)
    (e.rxFrames (raiseSignal (sig k) x).stepNum)).2

end OrdinaryCheck

variable {live : List RxCompletion} {c : RxCompletion} {m : Ram}

theorem Active.slotInputs (a : Active e sig b h live k x)
    (path : Span e sig (OrdinaryCheck w e sig) k x j y) :
    Frame DmaRun.InputByte x.cpu.external y.cpu.external := by
  have pair := path.fold (fun i z => Active e sig b h live i z ∧
      Frame DmaRun.InputByte x.cpu.external z.cpu.external) ⟨a,.refl _⟩ (by
    rintro _ _ _ _ ⟨pre,frame⟩ edge chk
    exact ⟨(pre.edge edge chk.preserves).1,frame.trans
      (chk.inputs edge pre.scheduled.dma (pre.stepTargets edge chk.preserves))⟩)
  exact pair.2

theorem Active.ordinary (a : Active e sig b h live k x)
    (path : Span e sig (OrdinaryCheck w e sig) k x j y) :
    Active e sig b h live j y ∧ ∀ d ∈ live, Frame (Held d) x.cpu.external y.cpu.external :=
  a.through (path.map fun _ _ _ _ _ check => check.preserves)

theorem Refill.ordinary (a : Refill e sig b h c live m k x)
    (path : Span e sig (OrdinaryCheck w e sig) k x j y) :
    Refill e sig b h c live m j y ∧ Frame (Held c) x.cpu.external y.cpu.external := by
  have before : Reading e sig b h c live k x := a.active
  obtain ⟨after,hold⟩ := before.ordinary path
  have inputs := before.slotInputs path
  exact ⟨⟨after,a.sq.trans (inputs.mono fun _ hp => .inr (.inr (.inl hp)))⟩,
    hold c List.mem_cons_self⟩

end Kernel.Proofs.Direct.RunService
