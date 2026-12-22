import Kernel.Proofs.VisitChmodBody
import Kernel.Proofs.FamilyPathsResolveCallerSlot
import Kernel.Proofs.FamilyPathsSlotSegments

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.VisitChmod
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (PassiveEffects VisitInvariant)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept EndAt)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles (AllowedEntry ChmodCall ResolveInputs)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a h c : PlatformState} {j k l t n : Nat} {i : Fin 16} {ip : Addr} {x y : View}
    {o : StepObs}

theorem ChmodCall.resolveS (handler : KernelHandler w e sig)
    (entry : AllowedEntry i (view h)) (out : ChmodCall (view h).regs (view h).ram (view c))
    (inputs : ResolveInputs w e i c) (kc : SlotModel.KernelState c)
    (hm : restricted w c.cpu.external) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (Resolve.CallTickS w e sig) cost t c
      (Resolve.CallResult w e sig t c 0x123fe30 0x204342) := by
  refine Resolve.resolvePlanS handler inputs.ready kc hm out.pc out.sp ⟨by decide,by decide⟩
    out.fetch (out.proc.trans entry.proc) ?_ inputs.layout inputs.tree inputs.back inputs.slot ?_
    ?_ out.outputs (by decide) inputs.cwd inputs.parents
  · rw [out.buf]
    exact ⟨by decide,by decide⟩
  · rw [out.name]
    exact ⟨by decide,by decide⟩
  · rw [out.name,out.buf]
    decide

def RowStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) :
    Check :=
  fun t u v o => valid w ∧ BodyStep w e sig (Paths.BodyTick w e sig b) t u v o

theorem RowStep.check (hit : RowStep w e sig b k a c o) :
    Assembly.Slice.StrongTick w e sig b k a c o ∧ RunService.GuardedCpu w e sig k a c o := by
  obtain ⟨hw,leaf | tick⟩ := hit
  · exact NetRun.DenialVisit.Leaf.checked hw leaf
  · exact Paths.BodyTick.check tick

theorem RowStep.effects (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (hit : RowStep w e sig b k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k)) :
    PassiveEffects VisitInvariant w e sig b k := by
  obtain ⟨_,leaf | tick⟩ := hit
  · exact NetRun.DenialVisit.Leaf.visitEffects hb edge leaf
  · exact Paths.BodyTick.effects hb edge tick

end Kernel.Proofs.Direct.SlotModel.FsRun.VisitChmod
