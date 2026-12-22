import Kernel.Proofs.NicAdminMacStrongSteps
import Kernel.Proofs.AssemblyStrongTick
import Kernel.Proofs.FamilyForkExhaustedPost
import Kernel.Proofs.ProcessRunForkBirth

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open SlotModel.SysTransition (IssuedCall PidStep)
open Assembly.Slice (StrongTick StrongCosted)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {k n : Nat} {i : Fin 16} {ip : Addr}

theorem FStep.strong {t : Nat} {a c : PlatformState} {o : StepObs} (h : FStep w e sig t a c o) :
    StrongTick w e sig b t a c o := by
  rcases h with hist | s
  · exact ⟨NicAdmin.Mac.checkedPid (.inr hist),NicAdmin.Mac.pairedPid (.inr hist)⟩
  · exact ⟨⟨(RunGuardCold.Altered.Step.ofAvoid s roles_kept).checked,
      .inl (NicAdmin.Mac.ordinary s.1.kernel s.1.safe)⟩,
      Or.inl (RunIngress.PairedAny.kernel s.1.kernel)⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
