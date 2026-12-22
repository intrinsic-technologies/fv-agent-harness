import Kernel.Proofs.ProcessFileBytesPaths
import Kernel.Proofs.ProcessFileBytesReleaseLaw

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.Checked.Execution Kernel.Proofs.KernelObjects.Ramfs
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
open RunGuardCold.Fresh (RepliedW)
open Assembly.Slice (AnswerStop)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000
set_option backward.isDefEq.lazyWhnfCore true

theorem releaseRow (schedule : ResumeAnswer)
    (release : ∀ {w e sig b j i n ip t}, PhysicalEntry LiveQueueVisits w e sig b j i →
      IssuedCall w e sig b j i n ip →
      let s := traceWith e sig b
      (nr s j = 5 ∨ nr s j = 28) → j < t → (s t).cpu.CPL = 3 →
      ∃ m d, j < m ∧ m ≤ t ∧ s m = d ∧ AnswerStop w e sig b j i m d ∧
        Along s (j+1) m ∧ Peers s j i d) :
    NonWriteRow (fun n => n = 5 ∨ n = 28) := by
  intro w e sig b j i n ip t ent call which cov adj
  obtain ⟨m,d,lo,hi,actual,stop,along,peers⟩ := release ent call which adj.order adj.later
  exact fromAnswer schedule ent cov adj lo hi actual ⟨stop,peers⟩ along.protectedRows

theorem removeRow (dispatch : Dispatch) (answer : ProcessFilePool.WideAnswer)
    (schedule : ResumeAnswer)
    (body : ∀ {w e sig b j i n ip l h num}, PhysicalEntry LiveQueueVisits w e sig b j i →
      IssuedCall w e sig b j i n ip → ProcessFiles.Arrived w e sig b j i ip num l h →
      (num = 13 ∨ num = 14) →
      ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (fun _ a _ _ => a.cpu.CPL = 0) cost l h (fun t c =>
        RepliedW w e sig b j i ip t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
        ∀ u : Files.Inode, 0 < Files.size c.cpu.external u →
          Span e sig (fun _ a d _ => Frame (Region u) a.cpu.external d.cpu.external) l h t c)) :
    NonWriteRow (fun n => n = 13 ∨ n = 14) := by
  intro w e sig b i v n ip j ent call which cov adj
  have small : nr (traceWith e sig b) i < 34 := by omega
  apply fromArrival ent cov adj (dispatch ent call rfl small) (fun hit => hit.1)
    (fun hit => tickRegion hit)
  intro l h _ arrived lo hi atL kept
  obtain ⟨cost,pos,one⟩ := body ent call arrived which
  apply fromBody answer schedule ent call cov adj lo hi atL kept one pos (fun step => step)
  rintro t c ⟨rp,nb,frames⟩ _
  refine ⟨rp,nb,?_⟩
  intro state u live
  rw [state] at live
  exact ((frames u live).traced atL (cov.mono hi)).2.2

end Kernel.Proofs.Direct.ProcessFileBytes
