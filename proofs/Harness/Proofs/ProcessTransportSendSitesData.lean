import Harness.Proofs.ProcessTransportSendSitesSteps
import Harness.Proofs.ProcessSlotLoadForms
import Harness.Proofs.ProcessSlotStoreForms
import Harness.Proofs.ProcessSlotStoreSpec
import Harness.Proofs.ProcessSlotExtendForms
import Harness.Proofs.ProcessSlotWriteAluSpec
import Harness.Proofs.ProcessSlotReadAluSpec

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Sender
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t i : Nat} {bs : List UInt8}

open Kernel.Proofs.Direct.UserStepBus (LoadForm StoreEncoding)

theorem dataAt {j n len : Nat} {s u : Slot.CPU} {am : AddrMode}
    (h : SiteInput r t i j s u bs) (access : siteAccess i = .data n am)
    (length : bs.length = len) :
    OperandBytes s (am.addr s (BitVec.add s.RIP (BitVec.ofNat 64 len))) n := by
  rw [h.ip, ← length]
  have ok := h.operand
  rw [access] at ok
  exact ok

theorem load (p : Horizon r k t) (run : LoadForms) {am : AddrMode} {len n : Nat}
    {dst : BitVec 5} {update : BitVec n → BitVec 64 → BitVec 64}
    (form : LoadForm bs am len n dst update)
    (pin : Slice image i bs) (size : siteLength i = bs.length := by rfl)
    (access : siteAccess i = .data (n / 8) am := by rfl)
    (length : bs.length = len := by rfl)
    (live : Enough 0 (liveOut i) := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have operand := dataAt h access length
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    form (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl,operand.perms.1⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project live)

theorem store (p : Horizon r k t) (run : StoreSteps) {am : AddrMode} {len n : Nat}
    {src : Operand n ⊕ BitVec n} (form : StoreEncoding am len bs n src)
    (pin : Slice image i bs) (size : siteLength i = bs.length := by rfl)
    (access : siteAccess i = .data (n / 8) am := by rfl)
    (length : bs.length = len := by rfl)
    (live : Enough 0 (liveOut i) := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have operand := dataAt h access length
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    form (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl,operand.perms.2⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project live)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Sender
