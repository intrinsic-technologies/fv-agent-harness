import Harness.Proofs.ProcessResultsSlots
import Harness.Proofs.ProcessResultsFinalize

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2600000

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open _root_.JobChannel.Harness Harness.Spec.Headline
open ToolsElf (headerAddr)

variable {s t u main : CPU} {f : Frame} {o : ResultIO.Observation}

structure Caller (main s : CPU) : Prop where
  stack : MainStack main
  stop : gpr main 14 = 1
  space : StackRoom s
  sp : stackPtr s + 0xd0 = stackPtr main
  ret : memLoad s.external (stackPtr s + 0xc8) 64 = pcAt 0x1be
  bp : memLoad s.external (stackPtr s + 0xc0) 64 = gpr main 5
  flag : memLoad s.external (stackPtr s + 0xb0) 64 = gpr main 14
  cap : memLoad s.external (stackPtr s + 0xa8) 64 = gpr main 13

theorem Caller.move (h : Caller main s) (save : SavedSlots s t) : Caller main t :=
  ⟨h.stack,h.stop,save.room h.space,by rw [save.sp,h.sp],
    (save.slots 0xc8 (by decide) (by decide)).trans h.ret,
    (save.slots 0xc0 (by decide) (by decide)).trans h.bp,
    (save.slots 0xb0 (by decide) (by decide)).trans h.flag,
    (save.slots 0xa8 (by decide) (by decide)).trans h.cap⟩

end JobChannel.HTTPS.Agent.ProcessResults
