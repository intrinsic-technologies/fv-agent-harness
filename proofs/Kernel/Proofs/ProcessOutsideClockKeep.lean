import Kernel.Proofs.ProcessOutsideWaitKeep
import Kernel.Proofs.VisitClockCallPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Clock
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open SlotModel.StackCopy (PhysKeep KStack)
open SlotModel.SysSeek (ReadByte)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def Keep (p : Addr) : Prop := PhysKeep p ∨ ReadByte p

omit [Kernel.Proofs.NetworkConfig] in
theorem awayStack : ∀ p, Keep p → ¬ KStack p := by
  rintro p (old|files)
  · exact PhysKeep.awayStack p old
  have := ScheduleProof.Wait.records files
  unfold FsRun.Records at this
  unfold KStack
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem stack_off {p : Addr} (hs : KStack p) : ¬ Keep p :=
  fun hp => awayStack p hp hs

omit [Kernel.Proofs.NetworkConfig] in
theorem nmi {q : Addr} (hq : Keep q) : ¬ NmiFrameBytes awsInterruptProfile q := by
  rcases hq with old|files
  · exact SlotModel.HighCert.stackPhysKeep_nmi old
  have := ScheduleProof.Wait.records files
  unfold FsRun.Records at this
  rw [InterruptFrame.inside]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem low {p : Addr} (hp : Keep p) : p.toNat < 2^32 := by
  rcases hp with old|files
  · exact SlotModel.HighCert.stackPhysKeep_low old
  have := ScheduleProof.Wait.records files
  unfold FsRun.Records at this
  omega

end Kernel.Proofs.Direct.ProcessOutside.Clock

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
copy_replay Kernel.Proofs.OutsideClock [
  Kernel.Proofs.Direct.SlotModel.StackCopy.PhysKeep =>
    Kernel.Proofs.Direct.ProcessOutside.Clock.Keep,
  Kernel.Proofs.Direct.SlotModel.StackCopy.PhysKeep.awayStack =>
    Kernel.Proofs.Direct.ProcessOutside.Clock.awayStack,
  Kernel.Proofs.Direct.SlotModel.StackCopy.PhysKeep.stack_off =>
    Kernel.Proofs.Direct.ProcessOutside.Clock.stack_off,
  Kernel.Proofs.Direct.SlotModel.HighCert.stackPhysKeep_nmi =>
    Kernel.Proofs.Direct.ProcessOutside.Clock.nmi,
  Kernel.Proofs.Direct.SlotModel.HighCert.stackPhysKeep_low =>
    Kernel.Proofs.Direct.ProcessOutside.Clock.low
] in Kernel.Proofs.Direct.SlotModel.NanoTime.Sys.ClockRow.clockHandlerPhysS
  Kernel.Proofs.Direct.SlotModel.NanoTime.Sys.ClockRow.invalidPhysS
  Kernel.Proofs.Direct.NetRun.DenialVisit.ClockCall.Tick.frame
