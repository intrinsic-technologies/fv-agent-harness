import Harness.Proofs.ProcessTransportHighSysSpec
import Harness.Proofs.ProcessServiceCallsStages
import Harness.Proofs.ProcessServiceCallsOutput
import Harness.Proofs.ServiceKeyPipes

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighSys
open _root_.Harness.Proofs.ProcessScrub (Wiping)
open _root_.Harness.Spec.Headline
open _root_.Harness.Spec.ServiceSlot (Resident access accessSize)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def PipeStage : Prop :=
  ∀ {r : KernelRun} {k t i : Nat} {p : Code.Port} {before s : Slot.CPU},
    ServiceTrace.Run r k t → ServiceTrace.Visit r k t i s → Request p s →
    ServiceTrace.Destinations s → Code.Port.Args p before s → p.Safe before →
    p.used before < (p.limit before).toNat →
    (p.fd = 0 → 0x100160390 ≤ (p.base before).toNat) →
    (p = .failure → Resident s.external access (List.replicate accessSize 0)) →
    (∃ a, k ≤ a ∧ a < i ∧ serviceArrival r a ServiceSite.pageConsumed = true ∧
      (p ≠ .failure → ¬ Wiping r a i)) →
    ServiceTrace.Stage r k t i fun l => ∃ b bs,
      Returned r k i t l p s b bs ∧ ∀ a, ¬ Wiping r a i → ¬ Wiping r a l

theorem Request.writeDestinations {p : Code.Port} {s : Slot.CPU}
    (req : Request p s) (write : p.fd = 1) : ServiceTrace.Destinations s := by
  rw [ServiceTrace.Destinations,req.number,write]
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · exact ((by decide : (1 : BitVec 64) ≠ 0) h).elim
  · exact ((by decide : (1 : BitVec 64) ≠ 32) h).elim
  · exact ((by decide : ¬ ((1 : BitVec 64) = 33 ∨ (1 : BitVec 64) = 35)) h).elim

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighSys
