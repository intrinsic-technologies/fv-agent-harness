import Harness.Spec.Headline.Wire
import Harness.Proofs.SpecSupport.Network.TCP.Filter
import Harness.Proofs.FamilyChoice

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

namespace Harness.Proofs.Headline.Transport

open JobChannel (Bytes)
open JobChannel.Network.TCP JobChannel.Network.Fixture
open Kernel.Spec.PacketFilter Harness.Spec.Headline

theorem checksum_eq (pre pseudo bs post : Bytes) (even : pseudo.length % 2 = 0) :
    checksum (pseudo ++ bs) = be16 (csumFold (csumAddBytes (total pseudo).toUInt32
      (buffer (pre ++ bs ++ post)) pre.length bs.length)).toNat := by
  rw [computed, accumulate, total_append _ _ even]
  simp only [Nat.toUInt32, UInt32.ofNat_add]

theorem pseudo_sum (cfg : FilterConfig) (n : Nat) (fits : n ≤ 1480) :
    total (pseudo cfg n) = total (addresses cfg) + 6 + n := by
  rw [pseudo,total_append _ _ (by simp),total_append _ _ (by simp),total_be16,
    Nat.mod_eq_of_lt (by omega : n < 65536)]
  rfl

end Harness.Proofs.Headline.Transport
