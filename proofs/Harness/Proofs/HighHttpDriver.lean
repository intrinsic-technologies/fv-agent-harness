import Harness.Proofs.HighHttpSpec
import Harness.Proofs.HighLinesSpec
import Harness.Proofs.ServiceHttpMachine

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Http Http.Cpu
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable [zone : SiteScope]

structure Driver where
  visit : Slot.CPU → List Bytes → Prop
  ordinary : ∀ {s u bs}, CertWalk s u → SameTransport s u → visit s bs → visit u bs
  line : ∀ {s : Slot.CPU} {ra : Word} {xs : Bytes} {k : Nat} {before : List Bytes},
    visit s before → [] ∉ before →
    Secure.Point s 0x21ee 19 [ra] → ra.toNat < memoryLimit Slot.Mem → SafeReturn ra →
    (∃ j, ra = pcAt j ∧ 0x1bda ≤ j ∧ j < 0x239d) →
    LineSpace s → ReadAhead s xs → metaCount s = k → k ≤ 65536 →
    ∃ u ans rest count bs, HighLines.LineReturn s u ra xs k ans rest count ∧
      Matches getLine xs k bs ans rest count ∧
      (ans.isSome → [] ∉ bs) ∧ visit u (bs.reverse ++ before)
  byte : ∀ {s : Slot.CPU} {ra : Word} {xs : Bytes} {before : List Bytes},
    visit s before → [] ∉ before →
    Secure.Point s 0x2345 13 [ra] → ra.toNat < memoryLimit Slot.Mem → SafeReturn ra →
    (∃ j, ra = pcAt j ∧ 0x1bda ≤ j ∧ j < 0x239d) →
    BlockSpace s → ReadAhead s xs →
    ∃ u b rest bs, HighLines.ByteReturn s u ra xs b rest ∧ OneByte xs bs b rest ∧
      (b.isSome → [] ∉ bs) ∧ visit u (bs.reverse ++ before)

def Parser : Prop :=
  ∀ (d : Driver) {s : Slot.CPU}, d.visit s [] → ResponseInput s (pcAt 0x1bd6) →
    ∃ u bs, d.visit u bs.reverse ∧ Result s u (Http.response bs) ∧ AllBlocksUsed bs

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
