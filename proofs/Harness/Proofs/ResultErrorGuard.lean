import Harness.Proofs.ResultError
import Harness.Proofs.ProcessResultsDecimalGuardSpec
import Harness.Proofs.ProcessResultsOverflowGuardSpec

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ProcessResults
open Overflow

theorem Err.Library.guarded (str : GuardedAppendString) (decimal : Decimal.GuardedSigned)
    (ch : GuardedAppendChar) (tail : GuardedTailString) : Err.Library True := by
  constructor
  · intro s a src xs bs ret buf room range sep data dst arg call low
    obtain ⟨t,out,path⟩ := str buf room range sep data dst arg call low
    exact ⟨t,out,fun _ => path⟩
  · intro s a xs ret buf room dst call low
    obtain ⟨t,out,path⟩ := decimal buf room dst call low
    exact ⟨t,out,fun _ => path⟩
  · intro s a xs b ret buf room dst arg call low
    obtain ⟨t,out,path⟩ := ch (b := b) buf room dst arg call low
    exact ⟨t,out,fun _ => path⟩
  · intro s src xs bs ret buf room range sep data dst arg ready ip top flags low
    obtain ⟨t,out,path⟩ := tail buf room range sep data dst arg ready ip top flags low
    exact ⟨t,out,fun _ => path⟩

theorem guardedErrorCall (str : GuardedAppendString) (decimal : Decimal.GuardedSigned)
    (ch : GuardedAppendChar) (tail : GuardedTailString) : GuardedErrorCall := by
  intro s a ret xs path name v call low room depth buf msg arg data bound
  obtain ⟨t,out,safe⟩ := Err.invoke (.guarded str decimal ch tail)
    call low room depth buf msg arg data bound
  exact ⟨t,out,safe True.intro⟩

end JobChannel.HTTPS.Agent.ProcessResults
