import Kernel.Proofs.VisitGetcwdBody

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VisitGetcwd
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Kernel.Proofs.Direct.SlotModel.SysTransition (CodeCheck SlotEdge)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b h : PlatformState} {j k l m : Nat} {i : Fin 16} {R : Resume.Post}

theorem effects (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (hit : BodyTick w e sig b i k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k)) :
    GuardedUpdate VisitInvariant w e sig b k := by
  rcases hit with leaf | ⟨⟨chk,park⟩,back⟩
  · exact (Leaf.visitEffects hb edge leaf).update
  have guard := SlotEdge.protected hb rfl edge (CodeCheck.slotEdge chk) trivial back
  have access := SysTransition.edgeAccess (CodeCheck.control chk).1.priv.1 guard
  exact (SysTransition.physEffects hb edge (CodeCheck.dropReadsX (CodeCheck.dropSlot chk))
    park.1 (SysTransition.slotStores_nic hb.1) access).update

theorem physical (cut : AtCut VisitInvariant w e sig b j l h)
    (seen : (traceWith e sig b j).cpu.CPL = 3)
    (dev : Assembly.Device w e sig b l h) (reg : RunService.Registration e sig b l h)
    (path : Resume.PlanCost e sig (BodyTick w e sig b i) m l h R) :
    Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) m l h R := by
  have atH := cut.actual
  subst h
  have cal := (cut.extra ⟨j,cut.order,seen⟩).calibrated
  refine guardedUpdatePlan cut.boot cut.covered dev reg cut.balance cal cut.held path ?_
    (fun _ _ edge hit => effects cut.boot edge hit)
  rintro t a c o _ (leaf | ⟨⟨_,park⟩,_⟩)
  · exact Leaf.checked cut.boot.1 leaf
  exact ⟨park.strong,park.1.2.2.2.2.1⟩

end Kernel.Proofs.Direct.SlotModel.VisitGetcwd
