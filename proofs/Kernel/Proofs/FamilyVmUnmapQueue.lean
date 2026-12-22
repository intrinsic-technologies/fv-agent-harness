import Kernel.Proofs.FamilyVmUnmapQueueKeep
import Kernel.Proofs.AssemblyQueueVisit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit.Memory
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (QueueCut ServiceVisits PhysicalEntry)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b y : PlatformState}
  {k l : Nat} {i : Fin 16}

theorem memoryQueueCut (entry : PhysicalEntry ServiceVisits w e sig b k i)
    (src : QueueCut e sig b k (traceWith e sig b k))
    (guarded : Span e sig (RunService.GuardedCpu w e sig) (k+1) (traceWith e sig b (k+1)) l y)
    (driver : Frame RunService.DriverWord (traceWith e sig b k).cpu.external y.cpu.external)
    (_counter : Frame RunService.CounterBytes (traceWith e sig b k).cpu.external y.cpu.external)
    (indices : Frame EgressRun.TxIndices (traceWith e sig b k).cpu.external y.cpu.external) :
    QueueCut e sig b l y := by
  apply (src.entry entry).quiet entry.here.boot guarded (fun s => s.toQuietCpu)
  · intro p hp
    refine (driver p hp).trans (entry.log.frame p (.inl ?_)).symm
    have := hp.range
    change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
    omega
  · intro p hp
    refine (indices p hp).trans (entry.log.frame p (.inl ?_)).symm
    change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
    unfold EgressRun.TxIndices Window at hp
    omega

end Kernel.Proofs.Direct.NetRun.DenialVisit.Memory
