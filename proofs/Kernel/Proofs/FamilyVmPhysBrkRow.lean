import Kernel.Proofs.FamilyVmPhysBrkBody
import Kernel.Proofs.FamilyVmPhysGrowRow
import Kernel.Proofs.FamilyVmBrkRow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly
open Kernel.Proofs.Direct.Assembly.Slice (CheckedTick StrongTick LaterUser UserResources)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtDispatchEntry IssuedCall GuardBytes)
open Kernel.Proofs.Direct.UserAlloc (BrkBounds)
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {model b : PlatformState}
  {t : Nat} {a d : PlatformState} {o : StepObs}

theorem PBrkTick.checked (hw : valid w) (h : PBrkTick w e sig t a d o) :
    StrongTick w e sig model t a d o ∧ RunService.GuardedCpu w e sig t a d o := by
  rcases h with h | h
  · exact PLogR.checked hw h
  · exact Leaf.checked (P := HistKept) hw h

theorem PBrkTick.visitEffects {k : Nat} (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (h : PBrkTick w e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k)) :
    PassiveEffects VisitInvariant w e sig b k := by
  rcases h with h | h
  · exact PLogR.visitEffects hb edge h
  · exact Leaf.visitEffects (P := HistKept) hb edge h

theorem PBrkTick.vm (h : PBrkTick w e sig t a d o) : VmLog w e sig model t a d o := by
  rcases h with h | h
  · exact PLogR.vm h
  · exact histVm h

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
