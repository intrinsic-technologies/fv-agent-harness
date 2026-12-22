import Kernel.Proofs.FamilyVmPhysGrowFinish
import Kernel.Proofs.FamilyVmPhysGrowAnswer
import Kernel.Proofs.FamilyVmPhysTransfer
import Kernel.Proofs.FamilyVmPhysMapVisit
import Kernel.Proofs.FamilyVmGrowRow
import Kernel.Proofs.VisitReadFreshAccess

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
  {s : Fin 16} {t : Nat} {a d : PlatformState} {o : StepObs}

theorem PGrowTick.keep (hw : valid w) (h : PGrowTick w e sig model s t a d o) :
    Frame GuardBytes a.cpu.external d.cpu.external ∧ d.cpu.CR3 = a.cpu.CR3 ∧ d.cpu.CPL = 0 := by
  rcases h with h | h | ⟨_,h⟩
  · exact ⟨h.1.1.frame.mono fun _ hp => .inr (.inl hp),h.1.1.kernel.root,h.1.1.kernel.priv.2⟩
  · exact ⟨h.1.1.frame.mono fun _ hp => .inr (.inl hp),h.1.1.kernel.root,h.1.1.kernel.priv.2⟩
  · exact h.keep hw

theorem PGrowTick.checked (hw : valid w) (h : PGrowTick w e sig model s t a d o) :
    StrongTick w e sig model t a d o ∧ RunService.GuardedCpu w e sig t a d o := by
  rcases h with h | h | ⟨_,h⟩
  · exact Leaf.checked (P := Registry.PC.Journal.kept) hw h
  · exact Leaf.checked (P := HistKept) hw h
  · exact h.checked hw

theorem PGrowTick.visitEffects {k : Nat} (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (h : PGrowTick w e sig b s k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (zero : s = 0 → ∃ j nr, Transport.request FsRun.lm pin (traceWith e sig b) j k nr) :
    PassiveEffects VisitInvariant w e sig b k := by
  rcases h with h | h | ⟨_,h⟩
  · exact Leaf.visitEffects (P := Registry.PC.Journal.kept) hb edge h
  · exact Leaf.visitEffects (P := HistKept) hb edge h
  · exact h.visitEffects hb edge zero

theorem mapPhysEdge (hw : valid w) {va : Addr}
    (h : Selected.MapPhysTickS w e sig model s va t a d o) : MapEdge w e sig t a d o :=
  have v := h.phys.vmLike hw
  ⟨v.roles,v.files,v.mxcsr,v.skip,fun _ => v.guarded,fun _ io => v.resources io,v.prior,v.tables⟩

def PGrowAll (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (model : PlatformState)
    (s : Fin 16) : Check := fun t a d o =>
  Registry.PC.Avoid.Step HistKept w e sig t a d o ∨ PGrowTick w e sig model s t a d o

theorem PGrowAll.edge (hw : valid w) (edge : Edge e sig t a d o) (h : PGrowAll w e sig model s t a d o) :
    MapEdge w e sig t a d o := by
  rcases h with h | h | h | ⟨_,h⟩
  · exact vmEdge edge (histStepVm (model := model) h)
  · exact vmEdge edge (leafVm (model := model) h)
  · exact vmEdge edge (histVm (model := model) h)
  · exact mapPhysEdge hw h

theorem PGrowAll.checked (h : PGrowAll w e sig model s t a d o) : CheckedTick w e sig model t a d o := by
  rcases h with h | h | h | ⟨_,h⟩
  · exact (histStepVm (model := model) h).step.2
  · exact (leafVm (model := model) h).step.2
  · exact (histVm (model := model) h).step.2
  · exact h.2.2.2.1

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
