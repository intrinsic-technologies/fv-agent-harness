import Kernel.Proofs.VisitFstatBody
import Kernel.Proofs.VisitFstatRoute
import Kernel.Proofs.VisitStatPathReply
import Kernel.Proofs.RoleLoaderDebugProtected

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (PhysicalTick PhysicalPlan PhysicalRow
  PhysicalEntry VisitInvariant DebugProtection transferHeld Transfer)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (FreshKeep)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall)
open Kernel.Proofs.Direct.Assembly.Slice (AnswerStop)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i : Fin 16} {ip : Addr} {j n : Nat}

theorem debugOf (hb : Booted pin w e b) : DebugProtection w e sig b :=
  fun act db ent pr => NetRun.debugDeliveryProtected hb act db ent pr

theorem liftV {k : Nat} {x y : PlatformState} {o : StepObs}
    (hit : FstatV w e sig i b k x y o) : BodyTickS w e sig i b k x y o :=
  hit.1.elim (fun leaf => .inl (Direct.NetRun.DenialVisit.RowLeaf.fixed
    (P := RunGuardCold.Fresh.HistKept) leaf)) (fun out => .inr ⟨out,hit.2⟩)

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit
