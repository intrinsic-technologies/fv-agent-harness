import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ProcessSlotRegLogicSpec
import Harness.Proofs.ProcessSlotRegMoveSpec
import Harness.Proofs.ProcessSlotReadAluSpec
import Harness.Proofs.ProcessSlotStoreForms
import Harness.Proofs.ProcessSlotStoreMov
import Harness.Proofs.ProcessSlotJumpSpec
import Harness.Proofs.ServiceElfOpsPlatform
import Harness.Proofs.ServiceElfOpsSecure

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.EntropyPC
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t i : Nat} {raw : List UInt8}

theorem logicSite (logic : RegLogicSteps) (p : Horizon r k t)
    (pin : Slice image i raw)
    (form : ∀ (known : Nat → Bool) (s : Slot.CPU),
      RegLogicEncoding known s raw (logicKnown known))
    (size : siteLength i = raw.length := by rfl)
    (mask : Enough 2240 (liveOut i) := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have out := logic (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) (form (knownAt s.RIP) s)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  have flags : FlagSet 2240 (logicKnown (knownAt s.RIP)) :=
    FlagSet.union (FlagSet.union (FlagSet.zf rfl) (FlagSet.sf rfl))
      (FlagSet.single (i := 11) rfl)
  exact SiteOutput.ofAfter out (flags.project mask)

theorem errorCode (move : RegMove.Transport) (p : Horizon r k t) :
    ExecutesSite r t 0x1626 := by
  intro j s u bytes h
  have pin : Slice image 0x1626 [0xb9, 0x00, 0x8c, 0xff, 0xff] :=
    Ops.pinned1626 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := move (.mov_r32_imm32 0xb9 (by decide) 0xffff8c00)
    (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  have z : knownAt s.RIP 6 = true := by rw [h.ip]; decide
  exact SiteOutput.ofAfter out ((FlagSet.zf z).project (by decide))

theorem successJump (jump : JmpRel8Step) (p : Horizon r k t) :
    ExecutesSite r t 0x1275 := by
  intro j s u bytes h
  have pin : Slice image 0x1275 [0xeb, 0x1a] :=
    Ops.pinned1275 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := jump (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0x1a (by rw [h.ip]; decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem addCount (add : ReadAlu.AddR64M64) (p : Horizon r k t) :
    ExecutesSite r t 0x1268 := by
  intro j s u bytes h
  have pin : Slice image 0x1268 [0x48, 0x03, 0x3b] :=
    Ops.pinned1268 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have mem : OperandBytes s ((AddrMode.base 3 .none).addr s (pcAt 0x1268 + 3)) 8 := h.operand
  have out := add (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0x48 (by decide) 7 (.base 3 .none) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl,mem.perms.1⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem storeCount (p : Horizon r k t) :
    ExecutesSite r t 0x126b := by
  intro j s u bytes h
  have pin : Slice image 0x126b [0x48, 0x89, 0x3b] :=
    Ops.pinned126b (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have mem : OperandBytes s ((AddrMode.base 3 .none).addr s (pcAt 0x126b + 3)) 8 := h.operand
  have out := movStoreStep (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0x48 (by decide) 7 (.base 3 .none) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl,mem.perms.2⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem initCount (stores : StoreSteps) (p : Horizon r k t) :
    ExecutesSite r t 0x121f := by
  intro j s u bytes h
  have pin : Slice image 0x121f [0x48, 0xc7, 0x01, 0, 0, 0, 0] :=
    Ops.pinned121f (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have mem : OperandBytes s ((AddrMode.base 1 .none).addr s (pcAt 0x121f + 7)) 8 := h.operand
  have out := stores (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.mov_m64_imm32 0x48 (by decide) (.base 1 .none) (by decide) (by decide) (by decide) 0)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl,mem.perms.2⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

theorem clearCount (stores : StoreSteps) (p : Horizon r k t) :
    ExecutesSite r t 0x1285 := by
  intro j s u bytes h
  have pin : Slice image 0x1285 [0x48, 0xc7, 0x03, 0, 0, 0, 0] :=
    Ops.pinned1285 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have mem : OperandBytes s ((AddrMode.base 3 .none).addr s (pcAt 0x1285 + 7)) 8 := h.operand
  have out := stores (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.mov_m64_imm32 0x48 (by decide) (.base 3 .none) (by decide) (by decide) (by decide) 0)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl,mem.perms.2⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.EntropyPC
