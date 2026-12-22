import Harness.Proofs.ServiceSecureStartStack
import Harness.Proofs.ServiceSecureSendStack
import Harness.Proofs.ProcessTransportCursorLibrary

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.QueueProof
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Http.Cpu Secure
open _root_.Harness.Spec.Headline
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

structure PostBase (u : Slot.CPU) : Prop where
  loc : stackPtr u + 8 = stackBuf u
  low : globalEnd + 464 ≤ (stackBuf u).toNat
  high : (stackBuf u).toNat + 1408 ≤ 0x103ff0000

def ApplicationBank (f : SecureForeign) (s : Slot.CPU) : Prop :=
  match f with
  | .mbedtls_ssl_write =>
    ∃ root j, PostBase root ∧ (j = 0x1bbb ∨ j = 0x1bca) ∧
      Upper s (stackPtr s) (pcAt 0x1764 :: sendBank root (pcAt j)) ∧
      stackPtr s + 8 + 64 = stackBuf root ∧ gpr s 3 = 0 ∧
      ((stackPtr s).toNat ≤ (gpr s 6).toNat ∨
        (0x10016067c ≤ (gpr s 6).toNat ∧ (gpr s 6).toNat + (gpr s 2).toNat ≤ 0x1013e7db0))
  | .mbedtls_ssl_handshake =>
    ∃ root x y z, PostBase root ∧
      Upper s (stackPtr s) (pcAt 0x1583 :: x :: y :: z :: startBank root (pcAt 0x1af5)) ∧
      stackPtr s + 88 = stackBuf root ∧ gpr s 3 = 0 ∧ memLoad s.external verifiedAddr 8 ≠ 1
  | .mbedtls_ssl_close_notify =>
    ∃ w b f, Upper s (stackPtr s) (pcAt 0x1863 :: w :: b :: f :: [pcAt 0x1b97])
  | _ => True

end JobChannel.HTTPS.Agent.ServiceElf.Transport.QueueProof
