import Kernel.Proofs.ProcessFileRegularBlock
import Kernel.Proofs.ProcessFilesReadFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem readRow {P : Ram → Prop} (scalar : ScalarRow P) (blocked : BlockedRow P)
    (step : AtResult P ReadAt) : CallRow P (fun nr => nr = 0) := by
  intro w e sig b j i n ip l ent call nr cov next old
  obtain ⟨t,le,_,ans⟩ := readResult ent call nr next.order (.inl next.user)
  have now := step ent call ans old
  by_cases block : (view (traceWith e sig b t)).regs[0] = KernelObjects.Dispatch.kBlock
  · have retry : Assembly.Slice.RetryNumber (regRax (traceWith e sig b j).cpu) := by
      rw [show regRax (traceWith e sig b j).cpu = 0 from BitVec.eq_of_toNat_eq nr]
      unfold Assembly.Slice.RetryNumber
      decide
    exact blocked ent call cov next le ans.1 retry block ans.2.1 now
  exact scalar ent call cov next le ans.1 block ans.2.1 now

theorem readMetadata {P : Ram → Prop} (stable : ∀ {m n}, Frame FsRun.Metadata m n → P m → P n) :
    AtResult P ReadAt := by
  intro w e sig b j i n ip t c ent _ ans old
  have mem := ans.preserved ent.start.boot.1
    (ent.log.frame.mono fun _ hp => .inr (.inr (.inr (.inl hp))))
  exact stable mem.1 old

end Kernel.Proofs.Direct.ProcessFiles.Regular
