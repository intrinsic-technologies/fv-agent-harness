import Kernel.Proofs.SlotPhysRxCheck
import Kernel.Proofs.NicAdminMacFollowRxCheck
import Kernel.Proofs.FamilyForkTamePlan

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (WithRx)
open Kernel.Proofs.Direct.SlotModel.StackCopy (PhysKeep TimeKeep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}

theorem stackPhysKeep_nmi {q : Addr} (hq : PhysKeep q) : ¬ NmiFrameBytes awsInterruptProfile q := by
  rw [InterruptFrame.inside]
  rcases hq.region with (t | c) | r | r
  · rcases TimeKeep.region t with h | h <;> omega
  · rcases c with c | c <;> unfold Window at c <;> omega
  all_goals omega

variable [Kernel.Proofs.NetworkConfig]

theorem physKeep_pause {k : Nat} {a c : PlatformState} {o : StepObs}
    (h : KernelPauseStep w e sig k a c o) : StoresAvoid PhysKeep e sig k a :=
  fun q v mem hq => stackPhysKeep_nmi hq (ProcessRun.Family.pauseStores h q v mem)

variable {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop} {I : Resume.Post}
  {m : Ram} {i : Fin 16} {va raw : Addr}

end Kernel.Proofs.Direct.SlotModel.HighCert
