import Kernel.Proofs.ProcessFileBytesVectorRange
import Kernel.Proofs.ProcessFileBytesSurvivors

namespace Kernel.Proofs.Direct.ProcessFileBytes.Vector
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.SymbolRegions
open ProcessView.Files (generation size)
open ProcessFiles (generation_read size_read)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {e : PlatformEnv} {sig : SignalSchedule} {b c : PlatformState}
    {j k n t a off : Nat} {s : TraceStates} {R : Resume.Post}

theorem Transfer.extend (first : Transfer s j k a off n)
    (tail : ∀ u pos, Transfer s k t u pos 0) : Transfer s j t a off n :=
  first.trans (tail a (off+n))

theorem phase (cover : CoveredPrefix e sig b j)
    (fs : RamfsInv FsRun.poolWords (traceWith e sig b j).cpu.external)
    (plan : Resume.PlanCost e sig Prior n j (traceWith e sig b j) R) :
    Resume.PrefixPlan e sig SlotModel.VectorIO.Writev.File.Prior j (traceWith e sig b j)
      (fun t c => traceWith e sig b t = c ∧ CoveredPrefix e sig b t ∧
        RamfsInv FsRun.poolWords c.cpu.external ∧
        (∀ u pos, Transfer (traceWith e sig b) j t u pos 0) ∧ R t c) := by
  refine (plan.history.toPrefix.map (Q := SlotModel.VectorIO.Writev.File.Prior)
    fun _ _ _ _ _ step => ⟨trivial,step.2⟩).weaken ?_
  rintro t c ⟨span,long,post⟩
  obtain ⟨cov,actual,steps⟩ := span.traced rfl cover
  subst c
  have records := span.fold (fun _ x => Frame FsRun.Metadata
    (traceWith e sig b j).cpu.external x.cpu.external)
    (.refl _) (fun _ _ _ _ fr _ h => fr.trans h.1.1)
  have agree := FsRun.metadata_agreement records
  have fields := MetaAgree.of_agreeOn agree (by simp [ramfsInvSupport])
  have protectedRows : Protected (traceWith e sig b) j t := by
    intro u _ l lo hi
    have kept := (steps l lo hi).1
    exact Region.ofFrames kept.1 kept.2 u
  refine ⟨rfl,cov,RamfsInv.of_agreeOn agree fs,?_,post⟩
  intro u pos
  refine ⟨by omega,?_,?_⟩
  · intro q
    simp only [Nat.lt_irrefl, and_false, ite_false]
    rw [generation_read,generation_read,size_read,size_read,fields.id q.isLt,fields.size q.isLt]
    exact ⟨rfl,rfl⟩
  intro q p old _
  apply protectedRows.backward fs
  rw [size_read] at old ⊢
  rw [fields.size q.isLt] at old
  exact old

end Kernel.Proofs.Direct.ProcessFileBytes.Vector
