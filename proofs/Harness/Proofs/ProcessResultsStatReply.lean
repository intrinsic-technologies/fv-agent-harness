import Harness.Proofs.ProcessResultsStatFailure
import Harness.Proofs.ProcessResultsStatMetadata
import Harness.Proofs.ProcessResultsDecimalLength

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ProcessResults.Stat
open Harness.Spec.Runtime

theorem guardedFormat (err : GuardedErrorCall) (num : Decimal.GuardedUnsigned)
    (last : Edit.GuardedTail) : GuardedFormat :=
  format (success num Decimal.unsignedLength last) (guardedAt207a err)

theorem reply (err : GuardedErrorCall) (num : Decimal.GuardedUnsigned)
    (last : Edit.GuardedTail) : Format :=
  unguard (guardedFormat err num last)

theorem command {r : KernelRun} {k n : Nat} (service : Call r k n)
    (err : GuardedErrorCall) (num : Decimal.GuardedUnsigned) (last : Edit.GuardedTail) :
    Command r k n .stat :=
  replay service (reply err num last)

end JobChannel.HTTPS.Agent.ProcessResults.Stat
