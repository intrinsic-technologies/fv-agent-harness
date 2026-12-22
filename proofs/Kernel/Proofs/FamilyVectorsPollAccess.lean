import Kernel.Proofs.FamilyVectorsPollPhysical
import Kernel.Proofs.SysTransitionBlocked

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (PassiveAccess phaseSample)
open Kernel.Proofs.Direct.ProcessRun (RoleBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {k : Nat} {o : StepObs}

theorem phase_stable (s : NetRun.Ready.PhaseEdge w e sig k a c o) :
    Frame (Resume.StableByte w) a.cpu.external c.cpu.external := by
  rcases s with pause | ⟨_,hit⟩
  · exact pause.stable
  · exact hit.frame

theorem phaseAccess (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (s : NetRun.Ready.PhaseEdge w e sig k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k)) :
    PassiveAccess e sig b k :=
  .inr (.inr ⟨NetRun.kernel_gap s.priv.1,fun _ => ((phaseSample s).guard hb rfl edge).1⟩)

theorem phaseBlocked (hw : valid w)
    (s : NetRun.Ready.PhaseEdge w e sig k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k))
    (h : Transport.blockedRetry FsRun.lm pin (traceWith e sig b) k) :
    Transport.blockedRetry FsRun.lm pin (traceWith e sig b) (k+1) := by
  have fr := phase_stable s
  exact blockedNext h (fr.mono fun _ hp => Inputs.stable hw (.inl (ProcessRun.role_workspace hp)))
    (fr.mono fun _ hp => Inputs.stable hw (SavedFrame.input hp)) s.root s.priv.2

end Kernel.Proofs.Direct.SlotModel.SysTransition
