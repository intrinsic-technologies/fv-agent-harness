import Harness.Proofs.ProcessResultsOverflowGuardSpec
import Harness.Proofs.ProcessResultsOverflowChar
import Harness.Proofs.ProcessResultsOverflowReturn

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessResults.Overflow
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open ToolsShared Harness.Spec.Headline
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

private theorem guarded {c : Region} {s t : CPU}
    (p : ToolsTrace.LocalPath c s t)
    (below : (pcAt c.base).toNat + c.bytes.length ≤ 0x1000018d9) :
    ProcessTools.Path ProcessTools.OffGate s t := by
  induction p with
  | nil => exact .nil _
  | @cons s t u member step _ ih =>
    have lt := Nat.lt_of_lt_of_le member.2 below
    refine .cons ⟨?_,?_⟩ step ih
    · intro eq
      rw [eq] at lt
      exact (by decide : ¬ ToolIO.toolArgsReturnPC.toNat < 0x1000018d9) lt
    · intro eq
      rw [eq] at lt
      exact (by decide : ¬ ToolIO.dispatchPC.toNat < 0x1000018d9) lt

theorem guardedAppendChar : GuardedAppendChar := by
  intro s a xs b ret h room dst src call low
  obtain ⟨t,out,path⟩ := charLocal h room dst src call low
  exact ⟨t,out,guarded path (by decide)⟩

theorem guardedAppendString : GuardedAppendString := by
  intro s a src xs bs ret h room area sep input ptr read call low
  obtain ⟨t,out,path⟩ := appendStringLocal h room area sep input ptr read call low
  exact ⟨t,out,guarded path (by decide)⟩

theorem guardedTailString : GuardedTailString := by
  intro s src xs bs ret h room area sep input ptr read ready ip slot resume low
  obtain ⟨t,out,path⟩ := tailStringLocal h room area sep input ptr read ready ip slot resume low
  exact ⟨t,out,guarded path (by decide)⟩

end JobChannel.HTTPS.Agent.ProcessResults.Overflow
