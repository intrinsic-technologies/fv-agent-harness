import Kernel.Proofs.UserRunInterval
import Kernel.Proofs.RunServiceRetire
import Kernel.Proofs.DmaRunDevice

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions RunSecurity
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k j l : Nat} {b c d : PlatformState} {i : Fin 16} {o : StepObs}

theorem Checked.localRing (h : Checked w e sig b k c i)
    (hb : Booted pin w e b) (dev : RunService.UserBoundary w e sig b k c) :
    RingContract w e sig b k c i awsInterruptProfile := by
  have current : RunService.Scheduled e sig b k c := by
    cases dev with
    | unused a => exact a.toScheduled
    | between a => exact a.toScheduled
    | teardown a _ => exact a.toScheduled
  have actual := current.actual
  subst c
  apply h.attempt.ring hb.1
  intro retired
  obtain ⟨_,ret⟩ := h.attempt.resolve_left fun gap => gap.1.not_retires retired
  exact DmaRun.device_at hb current.raised h.source.mappings dev.facts.1 dev.facts.2.1 dev.facts.2.2
    ret.step ret.writes.nic

theorem UserEdge.localRing (tick : UserEdge w e sig b i k c d o)
    (hb : Booted pin w e b) (user : c.cpu.CPL = 3) :
    RingContract w e sig b k c i awsInterruptProfile :=
  (tick.user user).1.localRing hb (tick.user user).2

end Kernel.Proofs.Direct.UserRun
