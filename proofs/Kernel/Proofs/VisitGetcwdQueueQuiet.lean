import Kernel.Proofs.VisitGetcwdFilter
import Kernel.Proofs.AssemblyLocalRow
import Kernel.Proofs.VisitWriteFreshLocalAnswer

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VisitGetcwd
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept kept_roles)
open Kernel.Proofs.Direct.RunService (QuietCpu GuardedCpu)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a h c : PlatformState} {j k l t : Nat} {i : Fin 16} {o : StepObs}

theorem BodyTick.quiet (hw : valid w) (hit : BodyTick w e sig b i t a c o) :
    QuietCpu e sig t a c o := by
  rcases hit with leaf | ⟨⟨_,park⟩,_⟩
  · exact (NetRun.DenialVisit.Leaf.checked (b := b) hw leaf).2.toQuietCpu
  exact park.1.2.2.2.2.1.toQuietCpu

theorem quietSpan (hw : valid w)
    (pre : Span e sig (SysTransition.PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (suffix : Span e sig (BodyTick w e sig b i) l h t c) :
    Span e sig (QuietCpu e sig) (j+1) (traceWith e sig b (j+1)) t c := by
  have front := (pre.map (Q := GuardedCpu w e sig) fun _ _ _ _ _ s => s.guarded hw).trans
    (hist.map fun _ _ _ _ _ s => (RunGuardCold.Altered.Step.ofAvoid s kept_roles).guarded hw)
  exact (front.map (Q := QuietCpu e sig) fun _ _ _ _ _ s => s.toQuietCpu).trans
    (suffix.map fun _ _ _ _ _ s => BodyTick.quiet hw s)

end Kernel.Proofs.Direct.SlotModel.VisitGetcwd
