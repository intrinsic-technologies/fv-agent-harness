import Kernel.Proofs.FlowCertAdminPhase
import Kernel.Proofs.NicExecNoBuffers
import Kernel.Proofs.RunServiceScheduled

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
open scoped Kernel.Proofs.Direct.Service
openEnaInternals

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {i : Nat} {o : StepObs} {t : BusCpu}

omit [Kernel.Proofs.NetworkConfig] in
theorem NoBuffers.tick (h : NoBuffers x) (bus : BusStep e x t)
    (svc : Nmi.LiveServiced w e x t y o)
    (bar : Frame x.nic.cfg.bar0Range.contains x.cpu.external t.external.ram) :
    NoBuffers y ∧ Frame RunService.CqPage t.external.ram y.cpu.external := by
  obtain ⟨u,hu,rfl,rfl⟩ := retired_iff.mp svc.exactStep
  have eq := RunSecurity.bus_unique hu bus
  subst u
  exact h.completeQuiet e t svc.quiet.2.2 bar

def prePostPhase (w : InitialWorld) : FlowCert.Phase w where
  pre := NoBuffers
  kept p := FlowCert.AdminKept w p ∨ RunService.CqPage p
  scratch := by
    rintro p (admin|cq)
    · exact (FlowCert.adminPhase w).scratch p admin
    · rw [InterruptFrame.inside]
      unfold RunService.CqPage Window at cq
      omega
  raise pre s := pre.raise s
  tick := by
    intro e x t y o prior bus svc bar
    obtain ⟨u,hu,rfl,rfl⟩ := retired_iff.mp svc.exactStep
    have eq := RunSecurity.bus_unique hu bus
    subst u
    obtain ⟨post,_,frame⟩ := prior.service e t (.quiet svc.quiet.2.2)
      (bar.mono fun _ hp => hp.bar x.nic.cfg)
    refine ⟨post,?_⟩
    rintro p ((stable|input)|cq)
    · exact svc.frame p stable.2
    · apply frame
      unfold PrePostByte DmaRun.BarStore DmaRun.ControlStore
      unfold FlowCert.AdminInput Window at input
      omega
    · exact frame p (PrePostByte.rx cq)

end Kernel.Proofs.Direct.NicExec
