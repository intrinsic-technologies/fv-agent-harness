import Kernel.Proofs.FamilyExecSlotRestoreTick
import Kernel.Proofs.FamilyExecQueueMap
import Kernel.Proofs.FamilyExecQueueGuards
import Kernel.Proofs.FamilyExecSlotUnmap
import Kernel.Proofs.AssemblyExecFailure
import Kernel.Proofs.AssemblyExecLoadSlot

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm (PLogR)
open Assembly.Slice (StrongTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d f : PlatformState} {k j t n l : Nat} {i : Fin 16} {ip : Addr} {o : StepObs}

def ExecBodyStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) : Check := fun k c d o =>
  PLogR w e sig k c d o ∨ ExecMapTickS w e sig b i k c d o ∨ ExecRestoreTickS i w e sig k c d o

theorem ExecBodyStep.checks (hw : valid w) (edge : Edge e sig k c d o)
    (h : ExecBodyStep w e sig b i k c d o) :
    StrongTick w e sig b k c d o ∧ RunService.GuardedCpu w e sig k c d o := by
  rcases h with unmap | page | rest
  · exact PLogR.checked hw unmap
  · exact ⟨ExecMapTick.strong (ExecMapTickS.old page),
      ExecMapTick.guarded hw (ExecMapTickS.old page)⟩
  · exact ⟨ExecRestoreTick.strong (ExecRestoreTickS.old rest) edge b,
      ExecRestoreTick.guarded hw (ExecRestoreTickS.old rest)⟩

theorem ExecBodyStep.effects (hb : Booted pin w e b) (other : i ≠ 0)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (hit : ExecBodyStep w e sig b i k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k)) : PassiveEffects VisitInvariant w e sig b k := by
  rcases hit with unmap | page | rest
  · exact PLogR.visitEffects hb edge unmap
  · exact ExecMapTickS.visitEffects hb edge page other
  · exact ExecRestoreTickS.visitEffects hb edge rest other

theorem ExecBodyStep.kept (hw : valid w) (h : ExecBodyStep w e sig b i k c d o) :
    Frame Registry.PC.Journal.kept c.cpu.external d.cpu.external := by
  have advance : ExecAdvance w e sig b k c d o →
      Frame Registry.PC.Journal.kept c.cpu.external d.cpu.external :=
    fun s q hq => hq.elim (s.roles q) (s.files q)
  rcases h with unmap | (leaf | ⟨r,_,page⟩) | ((leaf | copy) | seg)
  · have u := PLogR.vm (model := b) unmap
    exact fun q hq => hq.elim (u.roles q) (u.files q)
  · exact advance (execLeafAdvance leaf hw)
  · exact advance (execMapAdvance (execMapTame page.phys) hw)
  · exact advance (execLeafAdvance leaf hw)
  · exact advance (ExecElfTick.advance (ExecCopyTickS.old copy).1.tame hw)
  · exact fun q hq => hq.elim (seg.1.1.2.roles q) (seg.1.1.2.files q)

theorem ExecBodyStep.span (hw : valid w) (path : Span e sig (ExecBodyStep w e sig b i) j a l f) :
    Frame Direct.ProcessRun.RoleBytes a.cpu.external f.cpu.external ∧
      ∀ v, Frame (fdBytes v) a.cpu.external f.cpu.external := by
  have fr := path.fold (fun _ z => Frame Registry.PC.Journal.kept a.cpu.external z.cpu.external)
    (.refl _) fun _ _ _ _ old _ s => old.trans (ExecBodyStep.kept hw s)
  exact ⟨fr.mono fun _ => .inl,fun v => fr.mono fun _ hp => .inr (.inl ⟨v,hp⟩)⟩

theorem ExecBodyStep.physical {start : Nat} {Q : Resume.Post}
    (cut : AtCut VisitInvariant w e sig b start j a)
    (seen : ∃ q ≤ j, (traceWith e sig b q).cpu.CPL = 3)
    (origin : ServiceOrigin w e sig b j a) (other : i ≠ 0)
    (plan : Resume.PlanCost e sig (ExecBodyStep w e sig b i) n j a Q) :
    Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) n j a
      (fun l f => Q l f ∧ Frame Direct.ProcessRun.RoleBytes a.cpu.external f.cpu.external ∧
        (∀ v, Frame (fdBytes v) a.cpu.external f.cpu.external) ∧
        Span e sig (RunService.GuardedCpu w e sig) j a l f ∧ ServiceOrigin w e sig b l f) := by
  have actual := cut.actual
  subst a
  have hb := cut.boot
  have run := origin.guardPlan hb cut.covered cut.balance (cut.extra seen).calibrated cut.held
    plan.history (ExecBodyStep.checks hb.1)
    (fun _ _ edge hit => (ExecBodyStep.effects hb other edge hit).update)
  apply run.weaken
  rintro l f ⟨steps,_,out⟩
  obtain ⟨roles,files⟩ := ExecBodyStep.span hb.1 steps
  obtain ⟨t,y,dev,reg,cv,prior⟩ := origin
  have guarded : Span e sig (RunService.GuardedCpu w e sig) j _ l f :=
    steps.map fun _ _ _ _ edge s => (ExecBodyStep.checks hb.1 edge s).2
  exact ⟨out,roles,files,guarded,t,y,dev,reg,cv,prior.trans guarded⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
