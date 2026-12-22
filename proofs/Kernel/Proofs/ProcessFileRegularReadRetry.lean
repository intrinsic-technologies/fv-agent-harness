import Kernel.Proofs.ProcessFileRegularSchedule
import Kernel.Proofs.ProcessFilesReadTables
import Kernel.Proofs.ProcessPipeCallPark
import Kernel.Proofs.KeyHandoffFirst

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs (RamfsInv)
open SlotModel.SysTransition (readParkFrames retrySp_cases)
open SlotModel.SysSeek (ReadByte)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem readRetry {P : Ram → Prop}
    (motion : ∀ {m n}, RamfsInv FsRun.poolWords m → ReadMotion m n → P m → P n)
    (frame : ∀ {m n}, Frame ReadByte m n → P m → P n) : RetryRow P 0 := by
  intro w e sig b u ret idle first n flag k x j a t h nr cov le user
  obtain ⟨m,pos,plan⟩ := readParkFrames h nr
  obtain ⟨l,c,path,hi,out,_,_,_,res⟩ :=
    KeyHandoff.before_user plan.toPrefix h.facts.actual (cov.mono le)
      (fun step => step.2.1.1.1.kernel) le user
  have actual := (path.traced h.facts.actual (cov.mono le)).2.1
  have carry : Carries P (traceWith e sig b) j l := by
    unfold Carries
    rw [h.facts.actual,actual]
    obtain ⟨y,post,_,stable⟩ := res.2.2.2.2.2.2
    have move := readMotion (SlotModel.SysRead.retry_stack (retrySp_cases idle)) post
    have kept : Frame ReadByte y.ram c.cpu.external :=
      stable.mono fun _ hp => Inputs.stable h.facts.boot.1 (ReadByte.input hp)
    exact fun old => frame kept (motion h.facts.resources.tables.boot.fs move old)
  rcases Nat.eq_or_lt_of_le hi with rfl | lt
  · exact .inl carry
  exact .inr ⟨m,l,c,Nat.lt_of_lt_of_le (by omega) out.elapsed,lt,carry,out⟩

end Kernel.Proofs.Direct.ProcessFiles.Regular
