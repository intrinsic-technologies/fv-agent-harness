import Kernel.Proofs.FamilyExecCommitResetPlan
import Kernel.Proofs.FamilyExecSlotCopy
import Kernel.Proofs.FamilyExecSlotResetTrack

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Direct.SlotModel.SysTransition (costCarry)
open Kernel.Proofs.Direct.NetRun.DenialVisit (PassiveEffects VisitInvariant)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b c d : PlatformState} {j k t cost : Nat} {ip : Addr} {Q : View → Prop} {o : StepObs}

def ExecStackTickS (i : Fin 16) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) :
    Check := fun k c d o => ExecLeafTick w e sig k c d o ∨ ExecCopyTickS i w e sig k c d o

theorem ExecStackTickS.old (h : ExecStackTickS i w e sig k c d o) :
    ExecStackTick i w e sig k c d o :=
  h.imp id ExecCopyTickS.old

theorem ExecKernelVisit.resetTrackPlanS (v : ExecKernelVisit w e sig b i j a t d)
    (cut : CommitInput w e sig b k i ip j a) (hb : Booted pin w e b)
    (run : HighCert.ATrackS w (i ≠ 0) HighCert.physKeep (fun _ => False)
      (UserCopy.Bulk.slotStores true i) cost (view d) Q)
    (preserve : ∀ {z}, Q z → Frame (ExecResetKeep i) d.cpu.external z.ram) :
    Resume.PlanCost e sig (ExecStackTickS i w e sig) cost t d
      (ExecResetVisit w e sig b i j a d.cpu.external Q) := by
  have ready := HighCert.Ready.ofImage v.selected.ready v.selected.image v.resources.dma
  have plan := run.follow (i := t) (UserCopy.Bulk.slotStores.protects hb.1 true i)
    (kernelHandler (sig := sig) hb.2.1) ready v.selected.kernel (.refl _) (.refl _)
    (HighCert.policyBacking d.cpu.external Direct.HighCert.Policy.none)
    ⟨trivial,fun _ hp => hp⟩ (fun pause => Selected.physPauseAvoid pause)
  have carried := costCarry
    (X := fun q z _ _ => BootPair.ModelReplay w e sig q z ∧ z.cpu.CR3 = c6iMetalLayout.slotPml4 i)
    (H := fun _ y => restricted w y.cpu.external ∧ y.cpu.CR3 = c6iMetalLayout.slotPml4 i)
    plan ⟨v.availableFrom cut,v.selected.root⟩
    (fun _ chk cur => ⟨⟨chk.1.1.1.modelReplay cur.1,cur.2⟩,
      chk.1.1.1.retain cur.1,chk.1.1.1.root.trans cur.2⟩)
  have typed := carried.map (Q := ExecCopyTickS i w e sig) fun _ _ _ _ _ h => h
  apply (typed.history.map (Q := ExecStackTickS i w e sig) fun _ _ _ _ _ h => .inr h).weaken
  intro l f out
  have path := out.1.map (Q := ExecCopyTick i w e sig) fun _ _ _ _ _ s => ExecCopyTickS.old s
  obtain ⟨rd,kern,keep,data,z,post,mt,_⟩ := out.2.2.1.2
  have fr := (preserve post).trans (mt.direct.mem.mono fun _ hp => ExecResetKeep.input hp)
  have image := rd.toReady.image v.selected.image (execResetTables fr)
  have sec := path.map (Q := HighCert.KernelSecure (fun _ => False)
    (UserCopy.Bulk.slotStores true i) w e sig) fun _ _ _ _ _ s => s.1.tame.secure
  have sel := HighCert.KernelSecure.selected sec v.selected rd.toReady kern keep data image
  have steps := path.map (Q := ExecAdvance w e sig b) fun _ _ _ _ _ s =>
    ExecElfTick.advance s.1.tame hb.1
  exact ⟨v.resetAdvance hb steps sel data (fr.mono fun _ => .inl)
    (fun u => .inl (execResetBreak fr u)),fr,z,post,mt.direct⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
