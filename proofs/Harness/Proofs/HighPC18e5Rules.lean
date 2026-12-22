import Harness.Proofs.HighPC18e5Spec
import Harness.Proofs.ProcessTransportHighStep
import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ProcessSlotCallSpec
import Harness.Proofs.ProcessSlotCondSpec
import Harness.Proofs.ProcessSlotJumpSpec
import Harness.Proofs.ProcessSlotLoadForms
import Harness.Proofs.ProcessSlotReadAluSpec
import Harness.Proofs.ProcessSlotRegAlu
import Harness.Proofs.ProcessSlotRegLogicSpec
import Harness.Proofs.ProcessSlotRegMoveSpec
import Harness.Proofs.ProcessSlotRetSpec
import Harness.Proofs.ProcessSlotStackSpec
import Harness.Proofs.ProcessSlotStoreForms
import Harness.Proofs.ProcessSlotWordSpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC18e5
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup X86.Machine
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t i : Nat} {f : FormFamily} {bs : List UInt8}

theorem interval (p : Horizon r k t) (rule : SlotTransportFor f)
    (lo hi : Nat) (raw : List UInt8) (cert : High.Supports f lo raw)
    (pin : Slice image lo raw := by exact sectionAt (by decide +kernel))
    (len : siteLength lo = raw.length := by kernel_rfl)
    (gap : ∀ d : Fin (hi - (lo+1)), siteLength (lo+1+d.val) = 0 := by decide +kernel) :
    SiteRange r t lo hi :=
  High.covered p rule cert pin len gap

theorem preserving
    (form : ∀ (s : Slot.CPU) (phys : Bindings), s.RIP = pcAt i →
      (siteAccess i).Mapped s i bs.length →
      f JobChannel.Broker.Linked.Binary.Slot3.profile phys (knownAt (pcAt i))
        s bs (knownAt (pcAt i)))
    (dead : Enough 0 (liveOut i) := by decide +kernel) :
    High.Supports f i bs :=
  fun s phys ip op => ⟨_,form s phys ip op,(FlagSet.empty _).project dead⟩

theorem arithmetic {keep : Bool} (code : RegAlu bs keep)
    (flags : FlagSet (liveOut i) (regAluFlags keep (knownAt (pcAt i)))) :
    High.Supports regAluForm i bs :=
  fun _ _ _ _ => ⟨regAluFlags keep (knownAt (pcAt i)),⟨keep,code,fun _ h => h.2⟩,flags⟩

theorem logical {out : Nat → Bool}
    (code : ∀ s : Slot.CPU, RegLogicEncoding (knownAt (pcAt i)) s bs out)
    (flags : FlagSet (liveOut i) out) : High.Supports regLogicForm i bs :=
  fun s _ _ _ => ⟨out,⟨out,code s,fun _ h => h⟩,flags⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC18e5
