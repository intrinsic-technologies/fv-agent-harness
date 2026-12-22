import Kernel.Proofs.VisitStatPathReply
import Kernel.Proofs.VisitStatPathDenied
import Kernel.Proofs.AssemblyVisitSeek
import Kernel.Proofs.RoleLoaderDebugProtected

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (OrdinaryCall PhysicalRow VisitInvariant GuardedUpdate
  DebugProtection guardedUpdatePlan prefixVisitEffects transferHeld)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept FreshKeep)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall)
open Kernel.Proofs.Direct.ProcessRun (field lm)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

def SpecialLift : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState} {k : Nat}
    {i : Fin 16}, Booted pin w e b →
    Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
    OutStepS w e sig i k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
    RunGuardCold.StrongParkTick w e sig b k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k) →
    GuardedUpdate VisitInvariant w e sig b k

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath
