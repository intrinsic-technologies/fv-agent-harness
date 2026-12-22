import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ServiceElfOpsSecure
import Harness.Proofs.ProcessSlotLeaAndImmediateMove
import Harness.Proofs.ProcessSlotRegAlu
import Harness.Proofs.ProcessSlotRegLogicSpec
import Harness.Proofs.ProcessSlotCondSpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.SendBlock
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup
open X86 X86.Machine X86.Helpers X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t i : Nat}

private theorem mov64 (p : Horizon r k t) (rex modrm : UInt8)
    (pin : Slice image i [rex, 0x89, modrm])
    (hr : RexWPrefix rex.toBitVec := by decide) (hm : modrmMod modrm = 3 := by decide)
    (size : siteLength i = 3 := by rfl)
    (live : Enough (needed (pcAt i)) (liveOut i) := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have out := movRRStep (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    rex modrm hr hm (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  apply SiteOutput.ofAfter out
  rw [h.ip]
  exact fun _ hit => live.bit hit

theorem site1631 (p : Horizon r k t) : ExecutesSite r t 0x1631 :=
  mov64 (i := 0x1631) p 0x48 0xe5 (Ops.pinned1631 (σ := Slot.Mem) (by decide))

theorem site1637 (p : Horizon r k t) : ExecutesSite r t 0x1637 :=
  mov64 (i := 0x1637) p 0x48 0xd3 (Ops.pinned1637 (σ := Slot.Mem) (by decide))

theorem site163a (p : Horizon r k t) : ExecutesSite r t 0x163a :=
  mov64 (i := 0x163a) p 0x49 0xf6 (Ops.pinned163a (σ := Slot.Mem) (by decide))

theorem site1642 (p : Horizon r k t) : ExecutesSite r t 0x1642 :=
  mov64 (i := 0x1642) p 0x48 0xc1 (Ops.pinned1642 (σ := Slot.Mem) (by decide))

theorem site1661 (p : Horizon r k t) : ExecutesSite r t 0x1661 :=
  mov64 (i := 0x1661) p 0x4c 0xf7 (Ops.pinned1661 (σ := Slot.Mem) (by decide))

theorem site1664 (p : Horizon r k t) : ExecutesSite r t 0x1664 :=
  mov64 (i := 0x1664) p 0x48 0xde (Ops.pinned1664 (σ := Slot.Mem) (by decide))

theorem site166c (p : Horizon r k t) : ExecutesSite r t 0x166c :=
  mov64 (i := 0x166c) p 0x48 0xc1 (Ops.pinned166c (σ := Slot.Mem) (by decide))

private theorem immediate (p : Horizon r k t) (op : UInt8) (imm : BitVec 32)
    (pin : Slice image i (op :: immBytes 32 imm))
    (hop : MovImmOpcode op := by decide)
    (size : siteLength i = (op :: immBytes 32 imm).length := by rfl)
    (live : Enough (needed (pcAt i)) (liveOut i) := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have out := movR32ImmStep (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    op hop imm (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  apply SiteOutput.ofAfter out
  rw [h.ip]
  exact fun _ hit => live.bit hit

theorem site1645 (p : Horizon r k t) : ExecutesSite r t 0x1645 :=
  immediate (i := 0x1645) p 0xb8 0xffff9800 (Ops.pinned1645 (σ := Slot.Mem) (by decide))

theorem site1672 (p : Horizon r k t) : ExecutesSite r t 0x1672 :=
  immediate (i := 0x1672) p 0xba 0xffff9400 (Ops.pinned1672 (σ := Slot.Mem) (by decide))

theorem site166f (p : Horizon r k t) (rule : RegAluSteps) : ExecutesSite r t 0x166f := by
  intro j s u bytes h
  have pin : Slice image 0x166f [0x48, 0x39, 0xd8] :=
    Ops.pinned166f (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := rule (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.cmp_r64_r64 0x48 0xd8 (by decide) rfl) (bootPin r)
    (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  have flags : FlagSet 65 (regAluFlags false (knownAt s.RIP)) := FlagSet.cfZf rfl rfl
  exact SiteOutput.ofAfter out (flags.project (by decide))

private theorem testCount (p : Horizon r k t) (rule : RegLogicSteps)
    (pin : Slice image i [0x48, 0x85, 0xc9]) (size : siteLength i = 3)
    (live : Enough 2240 (liveOut i)) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have out := rule (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (.test_r64_r64 0x48 0xc9 (by decide) rfl) (bootPin r)
    (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  have flags : FlagSet 2240 (logicKnown (knownAt s.RIP)) :=
    (FlagSet.zf (known := logicKnown (knownAt s.RIP)) rfl).union
      ((FlagSet.sf (known := logicKnown (knownAt s.RIP)) rfl).union (FlagSet.single (i := 11) rfl))
  exact SiteOutput.ofAfter out (flags.project live)

theorem site164a (p : Horizon r k t) (rule : RegLogicSteps) : ExecutesSite r t 0x164a :=
  testCount (i := 0x164a) p rule (Ops.pinned164a (σ := Slot.Mem) (by decide)) rfl (by decide)

theorem site167a (p : Horizon r k t) (rule : RegLogicSteps) : ExecutesSite r t 0x167a :=
  testCount (i := 0x167a) p rule (Ops.pinned167a (σ := Slot.Mem) (by decide)) rfl (by decide)

private theorem select (p : Horizon r k t) (rule : CondStep) (cc : BitVec 4)
    (pin : Slice image i [0x0f, cmovOpcode cc, 0xc2]) (size : siteLength i = 3)
    (reads : KnownCondition (knownAt (pcAt i)) cc)
    (empty : liveOut i = 0) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have flags : KnownCondition (knownAt s.RIP) cc := h.ip.symm ▸ reads
  have out := rule (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    cc (.cmov32 0xc2 rfl) flags (bootPin r)
    (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by rw [empty]; decide))

theorem site1677 (p : Horizon r k t) (rule : CondStep) : ExecutesSite r t 0x1677 :=
  select (i := 0x1677) p rule 7 (Ops.pinned1677 (σ := Slot.Mem) (by decide)) rfl
    (by intro f; cases f <;> decide) (by decide)

theorem site167d (p : Horizon r k t) (rule : CondStep) : ExecutesSite r t 0x167d :=
  select (i := 0x167d) p rule 14 (Ops.pinned167d (σ := Slot.Mem) (by decide)) rfl
    (by intro f; cases f <;> decide) (by decide)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.SendBlock
