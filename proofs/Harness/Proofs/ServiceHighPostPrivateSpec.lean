import Harness.Proofs.ServiceHighPostMoves
import Harness.Proofs.HighMainCertPathSpec
import Harness.Proofs.ProcessScrubCleanWalk

set_option autoImplicit false
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPost
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Http.Cpu
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def PrivateEntry : Prop :=
  ∀ {s : Slot.CPU} {key body : Bytes}, PostReady s (pcAt 0x4aed) key body →
    ∃ u a, StartEntry s u (pcAt 0x4aed) key body ∧
      Pushed s a 0x1a83 (gpr s 5) ∧ ProtectedWalk a u

def PrivateReturn : Prop :=
  ∀ {s root : Slot.CPU}, At s 0x1b97 →
    stackPtr s + 0x5a8 + 48 = stackPtr root →
    floor ≤ (stackPtr s + 0x5a8).toNat →
    Upper s (stackPtr s + 0x5a8) (slots root (pcAt 0x4aed)) →
    ∃ u, Left root s u (pcAt 0x4aed) ∧ ProtectedWalk s u

attribute [local instance] SiteScope.noFill

def PrivateHeader : Prop :=
  ∀ {s root : Slot.CPU} {key body : Bytes},
    BeforeHeader root s (pcAt 0x4aed) 0x1b00 key body → dword s 0 ≠ 0 →
    ∃ a u, ProtectedWalk s u ∧ SendingHeader s a u key body.length

structure PrivateMoves : Prop where
  turn : ∀ {s root : Slot.CPU} {key body : Bytes},
    BeforeHeader root s (pcAt 0x4aed) 0x1af5 key body → dword s 0 ≠ 0 →
    ∃ u, ProtectedWalk s u ∧ Secure.Point u 0x12d6 7 [pcAt 0x1b00] ∧ CallEffect s u ∧
      ∀ {env : Secure.Environment Slot.Mem} {v : Slot.CPU} {value : Clock.Reading},
        Secure.Turned env u v value → Begun env root s v (pcAt 0x4aed) key body value
  body : ∀ {s root : Slot.CPU} {body : Bytes},
    AfterSend root s (pcAt 0x4aed) 0x1bbb body → dword s 0 ≠ 0 →
    ∃ u, ProtectedWalk s u ∧ Secure.Point u 0x16fd 13 [pcAt 0x1bca] ∧ CallEffect s u ∧
      Http.Cpu.BodyAt u (gpr u 7) body ∧ (gpr u 6).toNat = body.length ∧
      stackPtr u + 8 = stackBuf u ∧
      ∀ {env : Secure.Environment Slot.Mem} {v : Slot.CPU} {ok : Bool},
        Secure.Sent env u v body ok →
        Transmission env s v body ok ∧ AfterSend root v (pcAt 0x4aed) 0x1bca body
  response : ∀ {s root : Slot.CPU} {key body : Bytes},
    PostReady root (pcAt 0x4aed) key body → AfterSend root s (pcAt 0x4aed) 0x1bca body →
    dword s 0 ≠ 0 → PostDelta root s (stackPtr root).toNat →
    ∃ u, ProtectedWalk s u ∧ ResponseInput u (pcAt 0x1bd6) ∧
      CallEffect s u ∧ PostDelta root u (stackPtr root).toNat ∧
      ∀ {v : Slot.CPU}, ReadyToStep v → v.RIP = pcAt 0x1bd6 →
        stackPtr v = stackPtr u + 8 → Kept u v →
        ResponseDelta u v (stackPtr u).toNat → PostFrame root v (pcAt 0x4aed) 0x1bd6
  failed : ∀ {s root : Slot.CPU} {i : Nat}, PostFrame root s (pcAt 0x4aed) i →
    (i = 0x1af5 ∨ i = 0x1b00 ∨ i = 0x1bbb ∨ i = 0x1bca) →
    dword s 0 = 0 → (i ≠ 0x1af5 → gpr s 3 = 0) →
    ∃ u, ProtectedPath s u 0x1b5f ∧ PostFrame root u (pcAt 0x4aed) 0x1b5f ∧ dword u 3 = 0
  parsed : ∀ {s root : Slot.CPU}, PostFrame root s (pcAt 0x4aed) 0x1bd6 →
    ∃ u, ProtectedPath s u 0x1b5f ∧ PostFrame root u (pcAt 0x4aed) 0x1b5f ∧ dword u 3 = dword s 0

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPost
