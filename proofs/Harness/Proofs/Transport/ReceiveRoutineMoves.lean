import Harness.Proofs.Transport.ReceiveRoutine
import Harness.Proofs.ProcessTransportFormAckRead
import Harness.Proofs.ProcessTransportFormAckRegs

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvBlock.Routine
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t i : Nat}

private theorem copyReg (cut : Horizon r k t) (rex m : UInt8)
    (pin : Slice image i [rex,0x89,m]) (hr : RexWPrefix rex.toBitVec := by decide)
    (hm : modrmMod m = 3 := by decide) (len : siteLength i = 3 := by rfl)
    (flags : liveOut i = 0 := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin len
  subst bytes
  have out := movRRStep (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    rex m hr hm (bootPin r) (cut.cov.mono h.lt) h.before.user h.user h.event
    h.before.clear h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out (noLiveOut flags _)

theorem at1686 (cut : Horizon r k t) : ExecutesSite r t 0x1686 :=
  copyReg cut 0x48 0xe5 (Ops.pinned1686 (σ := Slot.Mem) (by decide))

theorem at168c (cut : Horizon r k t) : ExecutesSite r t 0x168c :=
  copyReg cut 0x48 0xd3 (Ops.pinned168c (σ := Slot.Mem) (by decide))

theorem at168f (cut : Horizon r k t) : ExecutesSite r t 0x168f :=
  copyReg cut 0x49 0xf6 (Ops.pinned168f (σ := Slot.Mem) (by decide))

theorem at1697 (cut : Horizon r k t) : ExecutesSite r t 0x1697 :=
  copyReg cut 0x48 0xc2 (Ops.pinned1697 (σ := Slot.Mem) (by decide))

theorem at16cf (cut : Horizon r k t) : ExecutesSite r t 0x16cf :=
  copyReg cut 0x48 0xc8 (Ops.pinned16cf (σ := Slot.Mem) (by decide))

theorem at16d9 (cut : Horizon r k t) : ExecutesSite r t 0x16d9 :=
  copyReg cut 0x4c 0xf7 (Ops.pinned16d9 (σ := Slot.Mem) (by decide))

theorem at16dc (cut : Horizon r k t) : ExecutesSite r t 0x16dc :=
  copyReg cut 0x48 0xde (Ops.pinned16dc (σ := Slot.Mem) (by decide))

theorem at16e4 (cut : Horizon r k t) : ExecutesSite r t 0x16e4 :=
  copyReg cut 0x48 0xc1 (Ops.pinned16e4 (σ := Slot.Mem) (by decide))

theorem at169a (cut : Horizon r k t) : ExecutesSite r t 0x169a := by
  intro j s u bytes h
  have pin : Slice image 0x169a [0x48,0x8b,0x05,0x77,0xea,0x05,0] :=
    Ops.pinned169a (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x5ea77).addr s (pcAt 0x169a + 7)) 8 :=
    h.operand
  have out := loadStep (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) (homeP := Slot.home)
    serviceSlotBase 0x48 (by decide) 0 (.rip 0x5ea77) (by decide) (by decide) (by decide)
    (bootPin r) (cut.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  exact SiteOutput.ofAfter out (noLiveOut (by decide) _)

theorem at16a1 (cut : Horizon r k t) : ExecutesSite r t 0x16a1 := by
  intro j s u bytes h
  have pin : Slice image 0x16a1 [0x48,0x8b,0x0d,0x78,0xea,0x05,0] :=
    Ops.pinned16a1 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have operand : OperandBytes s ((AddrMode.rip 0x5ea78).addr s (pcAt 0x16a1 + 7)) 8 :=
    h.operand
  have out := loadStep (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) (homeP := Slot.home)
    serviceSlotBase 0x48 (by decide) 1 (.rip 0x5ea78) (by decide) (by decide) (by decide)
    (bootPin r) (cut.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    ⟨rfl, by rw [h.ip]; exact operand.perms.1⟩ h.step
  exact SiteOutput.ofAfter out (noLiveOut (by decide) _)

theorem at16af (cut : Horizon r k t) (move : RegMove.Transport) : ExecutesSite r t 0x16af :=
  regMoveSite move cut (raw := [0xb8,0,0x98,0xff,0xff])
    (Ops.pinned16af (σ := Slot.Mem) (by decide))
    (.mov_r32_imm32 0xb8 (by decide) 0xffff9800)

theorem at16c5 (cut : Horizon r k t) (move : RegMove.Transport) : ExecutesSite r t 0x16c5 :=
  regMoveSite move cut (raw := [0x48,0xba,0xdb,0x34,0xb6,0xd7,0x82,0xde,0x1b,0x43])
    (Ops.pinned16c5 (σ := Slot.Mem) (by decide))
    (.mov_r64_imm64 0x48 0xba (by decide) (by decide) 0x431bde82d7b634db)

theorem at16ea (cut : Horizon r k t) (move : RegMove.Transport) : ExecutesSite r t 0x16ea := by
  intro j s u bytes h
  have pin : Slice image 0x16ea [0xba,0,0x98,0xff,0xff] :=
    Ops.pinned16ea (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := move (.mov_r32_imm32 0xba (by decide) 0xffff9800)
    (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (bootPin r) (cut.cov.mono h.lt) h.before.user h.user h.event
    h.before.clear h.before.mapped h.ready h.before.agree h.code h.step
  have keep : FlagSet 65 (knownAt s.RIP) := by
    rw [h.ip]
    exact FlagSet.cfZf (by decide) (by decide)
  exact SiteOutput.ofAfter out (keep.project (by decide))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvBlock.Routine
