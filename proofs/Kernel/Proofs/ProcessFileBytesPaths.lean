import Kernel.Proofs.ProcessFileBytesHandler
import Kernel.Proofs.ProcessFileBytesPathSpec

namespace Kernel.Proofs.Direct.ProcessFileBytes
open X86.Machine Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
open Assembly.Slice (Refused)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000
set_option backward.isDefEq.lazyWhnfCore true

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {i j num : Nat} {v : Slot}

theorem tickRegion {k : Nat} {a c : PlatformState} {o : StepObs}
    (step : ProcessFilePool.Tick k a c o) (u : Files.Inode) :
    Frame (Region u) a.cpu.external c.cpu.external :=
  Region.ofFrames (step.2.1.mono fun _ hp => .inl hp) step.2.2 u

variable [Kernel.Proofs.NetworkConfig]

theorem filePlan (schedule : ResumeAnswer)
    (ent : PhysicalEntry LiveQueueVisits w e sig b i v)
    (cov : CoveredPrefix e sig b j) (adj : Adjacent (traceWith e sig b) i j)
    (plan : Resume.PrefixPlan e sig ProcessFilePool.Tick (i+1) (traceWith e sig b (i+1))
      (Stopped w e sig b i v)) : Backward (traceWith e sig b) (i+1) j :=
  fromPlan schedule ent cov adj plan (fun hit => hit.1) (fun hit => tickRegion hit)

theorem numberRow (schedule : ResumeAnswer) (plan : NumberWithPeers num) :
    NonWriteRow (fun n => n = num) := by
  intro _ _ _ _ _ _ _ _ _ ent call eq cov adj
  exact filePlan schedule ent cov adj (plan ent call eq)

theorem refusedRow (schedule : ResumeAnswer)
    (plan : ∀ {w e sig b j i n ip}, PhysicalEntry LiveQueueVisits w e sig b j i →
      IssuedCall w e sig b j i n ip → Refused (nr (traceWith e sig b) j) (traceWith e sig b) j →
      Resume.PrefixPlan e sig ProcessFilePool.Tick (j+1) (traceWith e sig b (j+1))
        (Stopped w e sig b j i)) : NonWriteRow (fun n => 37 ≤ n) := by
  intro _ _ _ _ _ _ _ _ _ ent call big cov adj
  exact filePlan schedule ent cov adj (plan ent call (.inl big))

theorem pathRow (dispatch : Dispatch) (deny : DenyWithPeers) (answer : ProcessFilePool.WideAnswer)
    (schedule : ResumeAnswer) (checked : ProcessFiles.CheckedNumber num)
    (body : Permitted num) : NonWriteRow (fun n => n = num) := by
  intro w e sig b i v n ip j ent call eq cov adj
  by_cases cap : ProcessRun.field (traceWith e sig b i) v ProcessRun.lm.procFsCapOff = 0
  · exact filePlan schedule ent cov adj (deny ent call (by rw [eq]; exact checked) cap)
  have small : num < 34 := by
    simp only [ProcessFiles.CheckedNumber,List.mem_cons,List.not_mem_nil,or_false] at checked
    omega
  apply fromArrival ent cov adj (dispatch ent call eq small) (fun hit => hit.1)
    (fun hit => tickRegion hit)
  intro l h _ arrived lo hi atL kept
  obtain ⟨cost,pos,one⟩ := body ent call arrived cap
  apply fromBody answer schedule ent call cov adj lo hi atL kept one pos (fun step => step)
  rintro t c ⟨rp,nb,frames⟩ _
  refine ⟨rp,nb,?_⟩
  intro state u live
  rw [state] at live
  exact ((frames u live).traced atL (cov.mono hi)).2.2

end Kernel.Proofs.Direct.ProcessFileBytes
