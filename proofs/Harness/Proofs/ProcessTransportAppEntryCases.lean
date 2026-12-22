import Harness.Proofs.ProcessTransportAppEntryRegs
import Harness.Proofs.ProcessSlotCallSpec
import Harness.Proofs.ProcessSlotJumpSpec
import Harness.Proofs.ProcessSlotStackSpec
import Harness.Proofs.ProcessSlotRetSpec
import Harness.Proofs.ProcessSlotReadAluSpec
import Harness.Proofs.ProcessSlotStoreSpec
import Harness.Proofs.ProcessSlotStoreForms

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t i : Nat} {raw : List UInt8}

private theorem noMask {known : Nat → Bool} (zero : liveOut i = 0) :
    ∀ n, (liveOut i).getLsbD n = true → known n = true := by
  rw [zero]
  exact FlagSet.empty known

private theorem slotBase (addr : Nat) (_ : Window.IsMapped Slot.pages addr) :
    Window.base Slot.home addr = slotByte 0 addr := by
  unfold Window.base RingThree.word slotByte
  rw [BitVec.ofNat_add]
  rfl

private theorem callSite (step : CallRelStep) (p : Horizon r k t) (disp : BitVec 32)
    (pin : Slice image i (encodeCallRel32 disp))
    (size : siteLength i = (encodeCallRel32 disp).length := by rfl)
    (access : siteAccess i = .push := by rfl)
    (target : (branchTarget (pcAt i) 5 (disp.signExtend 64)).toNat < Virtual.ceiling := by decide)
    (mask : Enough (needed (pcAt i)) (liveOut i) := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have operand := h.operand
  rw [access] at operand
  have room : OperandBytes s (pushAddr s) 8 := operand
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) disp
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    (by rw [h.ip]; exact target) ⟨rfl, room.perms.2⟩ h.step
  exact SiteOutput.ofAfter out (preservedMask h.ip mask)

private theorem branch8 (step : JccRel8Step) (p : Horizon r k t)
    (cc : BitVec 4) (disp : BitVec 8)
    (pin : Slice image i (jccOpcode8 cc :: immBytes 8 disp))
    (size : siteLength i = (jccOpcode8 cc :: immBytes 8 disp).length := by rfl)
    (reads : KnownCondition (knownAt (pcAt i)) cc := by
      intro f hf
      cases f <;> revert hf <;> decide)
    (target : (branchTarget (pcAt i) 2 (disp.signExtend 64)).toNat < Virtual.ceiling := by decide)
    (mask : Enough (needed (pcAt i)) (liveOut i) := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have valid : KnownCondition (knownAt s.RIP) cc := by rw [h.ip]; exact reads
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    cc disp valid (fun _ => by rw [h.ip]; exact target)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out (preservedMask h.ip mask)

private theorem branch32 (step : JccRel32Step) (p : Horizon r k t)
    (cc : BitVec 4) (disp : BitVec 32)
    (pin : Slice image i (0x0F :: jccOpcode32 cc :: immBytes 32 disp))
    (size : siteLength i = (0x0F :: jccOpcode32 cc :: immBytes 32 disp).length := by rfl)
    (reads : KnownCondition (knownAt (pcAt i)) cc := by
      intro f hf
      cases f <;> revert hf <;> decide)
    (target : (branchTarget (pcAt i) 6 (disp.signExtend 64)).toNat < Virtual.ceiling := by decide)
    (mask : Enough (needed (pcAt i)) (liveOut i) := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have valid : KnownCondition (knownAt s.RIP) cc := by rw [h.ip]; exact reads
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    cc disp valid (fun _ => by rw [h.ip]; exact target)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out (preservedMask h.ip mask)

theorem at12d6 (step : StackStep) (p : Horizon r k t) : ExecutesSite r t 0x12d6 := by
  intro j s u bytes h
  have pin : Slice image 0x12d6 [0x55] :=
    Ops.pinned12d6 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s (pushAddr s) 8 := h.operand
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.push 0x55 (by decide) operand.perms.2)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    h.step
  exact SiteOutput.ofAfter out (noMask (by decide))

theorem at12da (step : CallRelStep) (p : Horizon r k t) : ExecutesSite r t 0x12da :=
  callSite step p 0xffffee85 (Ops.pinned12da (σ := Slot.Mem) (by decide))

theorem at12e4 (step : ReadAlu.CmpM8Imm8) (p : Horizon r k t) : ExecutesSite r t 0x12e4 := by
  intro j s u bytes h
  have pin : Slice image 0x12e4 [0x80, 0x3D, 0x3D, 0xEE, 0x05, 0x00, 0x01] :=
    Ops.pinned12e4 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x5ee3d).addr s (pcAt 0x12e4 + 7)) 1 := h.operand
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.rip 0x5ee3d) (by decide) (by decide) (by decide) 0x1
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  exact SiteOutput.ofAfter out (statusMask (by decide) rfl rfl rfl)

theorem at12eb (step : JccRel8Step) (p : Horizon r k t) : ExecutesSite r t 0x12eb :=
  branch8 step p 5 0x36 (Ops.pinned12eb (σ := Slot.Mem) (by decide))

theorem at12f0 (step : JccRel8Step) (p : Horizon r k t) : ExecutesSite r t 0x12f0 :=
  branch8 step p 4 0x31 (Ops.pinned12f0 (σ := Slot.Mem) (by decide))

theorem at12ff (step : JccRel8Step) (p : Horizon r k t) : ExecutesSite r t 0x12ff :=
  branch8 step p 7 0x22 (Ops.pinned12ff (σ := Slot.Mem) (by decide))

theorem at1301 (step : ReadAlu.CmpR64M64) (p : Horizon r k t) : ExecutesSite r t 0x1301 := by
  intro j s u bytes h
  have pin : Slice image 0x1301 [0x48, 0x3B, 0x0D, 0x18, 0xEE, 0x05, 0x00] :=
    Ops.pinned1301 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x5ee18).addr s (pcAt 0x1301 + 7)) 8 := h.operand
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0x48 (by decide) 1 (.rip 0x5ee18) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  exact SiteOutput.ofAfter out (statusMask (by decide) rfl rfl rfl)

theorem at1308 (step : JccRel8Step) (p : Horizon r k t) : ExecutesSite r t 0x1308 :=
  branch8 step p 3 0x19 (Ops.pinned1308 (σ := Slot.Mem) (by decide))

theorem at1317 (step : MovStoreStep) (p : Horizon r k t) : ExecutesSite r t 0x1317 := by
  intro j s u bytes h
  have pin : Slice image 0x1317 [0x48, 0x89, 0x0D, 0xFA, 0xED, 0x05, 0x00] :=
    Ops.pinned1317 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x5edfa).addr s (pcAt 0x1317 + 7)) 8 := h.operand
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0x48 (by decide) 1 (.rip 0x5edfa) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.2⟩ h.step
  exact SiteOutput.ofAfter out (noMask (by decide))

theorem at1323 (step : StackStep) (p : Horizon r k t) : ExecutesSite r t 0x1323 := by
  intro j s u bytes h
  have pin : Slice image 0x1323 [0x5D] :=
    Ops.pinned1323 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s (stackPtr s) 8 := h.operand
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.pop 0x5d (by decide) operand.perms.1)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    h.step
  exact SiteOutput.ofAfter out (noMask (by decide))

theorem at1324 (step : RetStep) (p : Horizon r k t) : ExecutesSite r t 0x1324 := by
  intro j s u bytes h
  have pin : Slice image 0x1324 [0xC3] :=
    Ops.pinned1324 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s (stackPtr s) 8 ∧ (stackTop s).toNat < memoryLimit Slot.Mem := h.operand
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨⟨rfl, operand.1.perms.1⟩, operand.2⟩ h.step
  exact SiteOutput.ofAfter out (noMask (by decide))

theorem at1325 (step : StackStep) (p : Horizon r k t) : ExecutesSite r t 0x1325 := by
  intro j s u bytes h
  have pin : Slice image 0x1325 [0x55] :=
    Ops.pinned1325 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s (pushAddr s) 8 := h.operand
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.push 0x55 (by decide) operand.perms.2)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    h.step
  exact SiteOutput.ofAfter out (noMask (by decide))

theorem at1329 (step : StackStep) (p : Horizon r k t) : ExecutesSite r t 0x1329 := by
  intro j s u bytes h
  have pin : Slice image 0x1329 [0x41, 0x57] :=
    Ops.pinned1329 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s (pushAddr s) 8 := h.operand
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.pushRex 0x41 0x57 (by decide) (by decide) operand.perms.2)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    h.step
  exact SiteOutput.ofAfter out (noMask (by decide))

theorem at132b (step : StackStep) (p : Horizon r k t) : ExecutesSite r t 0x132b := by
  intro j s u bytes h
  have pin : Slice image 0x132b [0x41, 0x56] :=
    Ops.pinned132b (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s (pushAddr s) 8 := h.operand
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.pushRex 0x41 0x56 (by decide) (by decide) operand.perms.2)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    h.step
  exact SiteOutput.ofAfter out (noMask (by decide))

theorem at132d (step : StackStep) (p : Horizon r k t) : ExecutesSite r t 0x132d := by
  intro j s u bytes h
  have pin : Slice image 0x132d [0x41, 0x55] :=
    Ops.pinned132d (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s (pushAddr s) 8 := h.operand
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.pushRex 0x41 0x55 (by decide) (by decide) operand.perms.2)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    h.step
  exact SiteOutput.ofAfter out (noMask (by decide))

theorem at132f (step : StackStep) (p : Horizon r k t) : ExecutesSite r t 0x132f := by
  intro j s u bytes h
  have pin : Slice image 0x132f [0x41, 0x54] :=
    Ops.pinned132f (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s (pushAddr s) 8 := h.operand
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.pushRex 0x41 0x54 (by decide) (by decide) operand.perms.2)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    h.step
  exact SiteOutput.ofAfter out (noMask (by decide))

theorem at1331 (step : StackStep) (p : Horizon r k t) : ExecutesSite r t 0x1331 := by
  intro j s u bytes h
  have pin : Slice image 0x1331 [0x53] :=
    Ops.pinned1331 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s (pushAddr s) 8 := h.operand
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.push 0x53 (by decide) operand.perms.2)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    h.step
  exact SiteOutput.ofAfter out (noMask (by decide))

theorem at1339 (step : CallRelStep) (p : Horizon r k t) : ExecutesSite r t 0x1339 :=
  callSite step p 0xffffee26 (Ops.pinned1339 (σ := Slot.Mem) (by decide))

theorem at1340 (step : ReadAlu.CmpM8Imm8) (p : Horizon r k t) : ExecutesSite r t 0x1340 := by
  intro j s u bytes h
  have pin : Slice image 0x1340 [0x80, 0x3D, 0xE5, 0xED, 0x05, 0x00, 0x00] :=
    Ops.pinned1340 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x5ede5).addr s (pcAt 0x1340 + 7)) 1 := h.operand
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.rip 0x5ede5) (by decide) (by decide) (by decide) 0x0
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  exact SiteOutput.ofAfter out (statusMask (by decide) rfl rfl rfl)

theorem at1347 (step : JccRel32Step) (p : Horizon r k t) : ExecutesSite r t 0x1347 :=
  branch32 step p 5 0x2b7 (Ops.pinned1347 (σ := Slot.Mem) (by decide))

theorem at1353 (step : JccRel32Step) (p : Horizon r k t) : ExecutesSite r t 0x1353 :=
  branch32 step p 4 0x2ab (Ops.pinned1353 (σ := Slot.Mem) (by decide))

theorem at135d (step : CallRelStep) (p : Horizon r k t) : ExecutesSite r t 0x135d :=
  callSite step p 0xfffffc2c (Ops.pinned135d (σ := Slot.Mem) (by decide))

theorem at1365 (step : JccRel32Step) (p : Horizon r k t) : ExecutesSite r t 0x1365 :=
  branch32 step p 8 0x299 (Ops.pinned1365 (σ := Slot.Mem) (by decide))

theorem at1378 (step : JccRel32Step) (p : Horizon r k t) : ExecutesSite r t 0x1378 :=
  branch32 step p 7 0x286 (Ops.pinned1378 (σ := Slot.Mem) (by decide))

theorem at137e (p : Horizon r k t) : ExecutesSite r t 0x137e := by
  intro j s u bytes h
  have pin : Slice image 0x137e [0x48, 0x8B, 0x05, 0x9B, 0xED, 0x05, 0x00] :=
    Ops.pinned137e (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x5ed9b).addr s (pcAt 0x137e + 7)) 8 := h.operand
  have out := loadStep (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (homeP := Slot.home)
    slotBase 0x48 (by decide) 0 (.rip 0x5ed9b) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  exact SiteOutput.ofAfter out (noMask (by decide))

theorem at1388 (step : JccRel8Step) (p : Horizon r k t) : ExecutesSite r t 0x1388 :=
  branch8 step p 4 0xa (Ops.pinned1388 (σ := Slot.Mem) (by decide))

theorem at138d (step : JccRel8Step) (p : Horizon r k t) : ExecutesSite r t 0x138d :=
  branch8 step p 2 0x19 (Ops.pinned138d (σ := Slot.Mem) (by decide))

theorem at138f (step : JmpRel32Step) (p : Horizon r k t) : ExecutesSite r t 0x138f := by
  intro j s u bytes h
  have pin : Slice image 0x138f [0xE9, 0x70, 0x02, 0x00, 0x00] :=
    Ops.pinned138f (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0x270 (by rw [h.ip]; decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code
    h.step
  exact SiteOutput.ofAfter out (noMask (by decide))

theorem at13a1 (step : MovStoreStep) (p : Horizon r k t) : ExecutesSite r t 0x13a1 := by
  intro j s u bytes h
  have pin : Slice image 0x13a1 [0x48, 0x89, 0x05, 0x78, 0xED, 0x05, 0x00] :=
    Ops.pinned13a1 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x5ed78).addr s (pcAt 0x13a1 + 7)) 8 := h.operand
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0x48 (by decide) 0 (.rip 0x5ed78) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.2⟩ h.step
  exact SiteOutput.ofAfter out (noMask (by decide))

theorem at13a8 (step : StoreSteps) (p : Horizon r k t) : ExecutesSite r t 0x13a8 := by
  intro j s u bytes h
  have pin : Slice image 0x13a8 [0xC6, 0x05, 0x7D, 0xED, 0x05, 0x00, 0x01] :=
    Ops.pinned13a8 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x5ed7d).addr s (pcAt 0x13a8 + 7)) 1 := h.operand
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.mov_m8_imm8 (.rip 0x5ed7d) (by decide) (by decide) (by decide) 0x1)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.2⟩ h.step
  exact SiteOutput.ofAfter out (noMask (by decide))

theorem at13bc (step : MovStoreStep) (p : Horizon r k t) : ExecutesSite r t 0x13bc := by
  intro j s u bytes h
  have pin : Slice image 0x13bc [0x4C, 0x89, 0x3D, 0x55, 0xED, 0x05, 0x00] :=
    Ops.pinned13bc (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x5ed55).addr s (pcAt 0x13bc + 7)) 8 := h.operand
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0x4c (by decide) 7 (.rip 0x5ed55) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.2⟩ h.step
  exact SiteOutput.ofAfter out (noMask (by decide))

theorem at13cf (step : CallRelStep) (p : Horizon r k t) : ExecutesSite r t 0x13cf :=
  callSite step p 0xfba7 (Ops.pinned13cf (σ := Slot.Mem) (by decide))

theorem at13f8 (step : CallRelStep) (p : Horizon r k t) : ExecutesSite r t 0x13f8 :=
  callSite step p 0x143a8 (Ops.pinned13f8 (σ := Slot.Mem) (by decide))

theorem at13ff (step : JccRel32Step) (p : Horizon r k t) : ExecutesSite r t 0x13ff :=
  branch32 step p 5 0x1ff (Ops.pinned13ff (σ := Slot.Mem) (by decide))

theorem at1414 (step : CallRelStep) (p : Horizon r k t) : ExecutesSite r t 0x1414 :=
  callSite step p 0x1de67 (Ops.pinned1414 (σ := Slot.Mem) (by decide))

theorem at141b (step : JccRel32Step) (p : Horizon r k t) : ExecutesSite r t 0x141b :=
  branch32 step p 5 0x1e3 (Ops.pinned141b (σ := Slot.Mem) (by decide))

theorem at1438 (p : Horizon r k t) : ExecutesSite r t 0x1438 := by
  intro j s u bytes h
  have pin : Slice image 0x1438 [0x4A, 0x8B, 0x34, 0x28] :=
    Ops.pinned1438 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.sib 0 (some 13) 0 .none).addr s (pcAt 0x1438 + 4)) 8 := h.operand
  have out := loadStep (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (homeP := Slot.home)
    slotBase 0x4a (by decide) 6 (.sib 0 (some 13) 0 .none) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  exact SiteOutput.ofAfter out (noMask (by decide))

theorem at143c (p : Horizon r k t) : ExecutesSite r t 0x143c := by
  intro j s u bytes h
  have pin : Slice image 0x143c [0x4A, 0x8B, 0x54, 0x28, 0x08] :=
    Ops.pinned143c (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.sib 0 (some 13) 0 (.d8 0x8)).addr s (pcAt 0x143c + 5)) 8 := h.operand
  have out := loadStep (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (homeP := Slot.home)
    slotBase 0x4a (by decide) 2 (.sib 0 (some 13) 0 (.d8 0x8)) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  exact SiteOutput.ofAfter out (noMask (by decide))

theorem at1444 (step : CallRelStep) (p : Horizon r k t) : ExecutesSite r t 0x1444 :=
  callSite step p 0x23c02 (Ops.pinned1444 (σ := Slot.Mem) (by decide))

theorem at144b (step : JccRel32Step) (p : Horizon r k t) : ExecutesSite r t 0x144b :=
  branch32 step p 5 0x1b1 (Ops.pinned144b (σ := Slot.Mem) (by decide))

theorem at1462 (step : JccRel8Step) (p : Horizon r k t) : ExecutesSite r t 0x1462 :=
  branch8 step p 5 0xd0 (Ops.pinned1462 (σ := Slot.Mem) (by decide))

theorem at1475 (step : MovStoreStep) (p : Horizon r k t) : ExecutesSite r t 0x1475 := by
  intro j s u bytes h
  have pin : Slice image 0x1475 [0x48, 0x89, 0x05, 0x44, 0xEE, 0x15, 0x00] :=
    Ops.pinned1475 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x15ee44).addr s (pcAt 0x1475 + 7)) 8 := h.operand
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0x48 (by decide) 0 (.rip 0x15ee44) (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.2⟩ h.step
  exact SiteOutput.ofAfter out (noMask (by decide))

theorem at1484 (step : CallRelStep) (p : Horizon r k t) : ExecutesSite r t 0x1484 :=
  callSite step p 0x1d980 (Ops.pinned1484 (σ := Slot.Mem) (by decide))

theorem at1495 (step : CallRelStep) (p : Horizon r k t) : ExecutesSite r t 0x1495 :=
  callSite step p 0x1d99d (Ops.pinned1495 (σ := Slot.Mem) (by decide))

theorem at14a6 (step : CallRelStep) (p : Horizon r k t) : ExecutesSite r t 0x14a6 :=
  callSite step p 0x1d968 (Ops.pinned14a6 (σ := Slot.Mem) (by decide))

theorem at14b5 (step : CallRelStep) (p : Horizon r k t) : ExecutesSite r t 0x14b5 :=
  callSite step p 0x1db2a (Ops.pinned14b5 (σ := Slot.Mem) (by decide))

theorem at14bc (step : JccRel32Step) (p : Horizon r k t) : ExecutesSite r t 0x14bc :=
  branch32 step p 5 0x142 (Ops.pinned14bc (σ := Slot.Mem) (by decide))

theorem at14d0 (step : CallRelStep) (p : Horizon r k t) : ExecutesSite r t 0x14d0 :=
  callSite step p 0x1d6e6 (Ops.pinned14d0 (σ := Slot.Mem) (by decide))

theorem at14d7 (step : JccRel32Step) (p : Horizon r k t) : ExecutesSite r t 0x14d7 :=
  branch32 step p 5 0x127 (Ops.pinned14d7 (σ := Slot.Mem) (by decide))

theorem at14eb (step : CallRelStep) (p : Horizon r k t) : ExecutesSite r t 0x14eb :=
  callSite step p 0x1da19 (Ops.pinned14eb (σ := Slot.Mem) (by decide))

theorem at14f2 (step : JccRel32Step) (p : Horizon r k t) : ExecutesSite r t 0x14f2 :=
  branch32 step p 5 0x10c (Ops.pinned14f2 (σ := Slot.Mem) (by decide))

theorem at1514 (step : CallRelStep) (p : Horizon r k t) : ExecutesSite r t 0x1514 :=
  callSite step p 0x1d908 (Ops.pinned1514 (σ := Slot.Mem) (by decide))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry
