import Harness.Proofs.ProcessResultsDecimalUnsigned
import Harness.Proofs.ProcessResultsDecimalSigned
import Harness.Proofs.ProcessResultsOverflowCommon

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ProcessResults.Decimal
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared

private theorem liftStack : Lift := by
  intro s t xs P old d lo
  exact Overflow.move (s := s) (t := t) old d lo

theorem guardedUnsigned : GuardedUnsigned := unsignedCall liftStack
theorem guardedSigned : GuardedSigned := signedCall liftStack

private theorem ordinary {pc : Nat} {digits : Word → Bytes} (guarded : GuardedCall pc digits) :
    DecimalCall pc digits := by
  intro s a xs ret old room ptr call low
  obtain ⟨t,result,_⟩ := guarded old room ptr call low
  exact ⟨t,result⟩

theorem signedDecimal : SignedDecimal := ordinary
  (pc := 0x1330) (digits := fun v => _root_.JobChannel.Harness.literal (toString v.toInt))
  guardedSigned

end JobChannel.HTTPS.Agent.ProcessResults.Decimal
