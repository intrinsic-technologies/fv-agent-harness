import Kernel.Proofs.ProcessFileStatRow
import Kernel.Proofs.ProcessFilesDomainFrame
import Kernel.Proofs.ProcessFileBlocksFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86.Machine
open WriteLeaf (CheckedBlocks)
set_option autoImplicit false
set_option maxRecDepth 8192

theorem statPreserved {P : Ram → Prop}
    (keep : ∀ {m n}, P m → Frame FsRun.Metadata m n → P n) : AtResult P StatStop := by
  intro w e sig b j i n ip t c _ _ out old
  exact keep old ((StatStop.reads out).mono fun _ hp => .inl (.inl hp))

theorem statDomain : AtResult Domain StatStop :=
  statPreserved Domain.frame

theorem statBlocks : AtResult CheckedBlocks StatStop :=
  statPreserved CheckedBlocks.frame

end Kernel.Proofs.Direct.ProcessFiles.Regular
