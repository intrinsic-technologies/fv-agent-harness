import Kernel.Proofs.ProcessOutScheduleFrames
import Kernel.Proofs.PrepMapSeekChoice

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.ScheduleProof
set_option autoImplicit false

abbrev WaitFrames := FramedRetry SlotModel.SysSeek.ReadByte 24
abbrev PollFrames := FramedRetry SlotModel.SysSeek.ReadByte 30

omit [Kernel.Proofs.NetworkConfig] in
theorem readByteLaw {R : Relation} (law : PoolLaw R) : FrameLaw SlotModel.SysSeek.ReadByte R := by
  intro s k o hit
  apply law
  rintro q (tab|pool)
  · exact hit.2.1 q (.inl tab)
  exact hit.2.2 q pool

end Kernel.Proofs.Direct.ProcessOutside.ScheduleProof
