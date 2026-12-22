import Harness.Proofs.ProcessTransportCursorWalk
import Harness.Proofs.ProcessScrubWalk
import Harness.Proofs.ServiceHttpFinish
import Harness.Proofs.ServiceKeyRegions
import Harness.Proofs.ServiceStepsWindow

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Http.Cpu
open Launch.Machine (srcEnd textEnd)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

inductive EraseWalk [zone : SiteScope] (x : Word) (n : Nat) : Slot.CPU → Slot.CPU → Prop
  | nil (s) : EraseWalk x n s s
  | cons {s a t : Slot.CPU} (step : CertStep s a)
      (effect : ProtectedWrite s a ∨ ∃ i < n, PutByte s a 0x18db (bump x i) 0)
      (target : ProtectedTarget a) (tail : EraseWalk x n a t) : EraseWalk x n s t

def EraseBody [zone : SiteScope] : Prop :=
  ∀ {s : Slot.CPU} {x : Word} {n j : Nat},
    Launch.Machine.Frame s 0x18cc 1 [pcAt j] →
    (pcAt j).toNat < 0x100100000 → SafeReturn (pcAt j) →
    (pcAt j ≠ pcAt 0x49b8 ∧ pcAt j ≠ pcAt 0x1a82 ∧ pcAt j ≠ pcAt 0x18cc) →
    WritableRange s x n → 0 < n → textEnd ≤ x.toNat →
    srcEnd + 8 ≤ (stackPtr s).toNat →
    (x.toNat + n + 8 ≤ (stackPtr s).toNat ∨ (stackPtr s).toNat + 8 ≤ x.toNat) →
    gpr s 7 = x → (gpr s 6).toNat = n →
    ∃ t, EraseWalk x n s t ∧ Wiped s t x n ∧
      ∃ a, Binary.Change s a ((stackPtr s).toNat - 8) (stackPtr s).toNat ∧
        Binary.Change a t x.toNat (x.toNat + n)

def PostErases : Prop :=
  ∀ {s : Slot.CPU}, CleanupReady s → ∃ v u, AfterErases s v u ∧ CertWalk s u

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
