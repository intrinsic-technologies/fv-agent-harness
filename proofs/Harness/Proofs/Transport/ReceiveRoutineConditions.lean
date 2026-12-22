import Harness.Proofs.Transport.ReceiveRoutine
import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ProcessSlotCondSpec
import Harness.Proofs.ProcessSlotJumpSpec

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

private theorem cmovSite (cut : Horizon r k t) (step : CondStep)
    (cc : BitVec 4) (raw : List UInt8) (pin : Slice image i raw) (op : CondCode cc raw)
    (reads : KnownCondition (knownAt (pcAt i)) cc := by intro f; cases f <;> decide)
    (len : siteLength i = raw.length := by rfl)
    (flags : Enough 0 (liveOut i) := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin len
  subst bytes
  have cond : KnownCondition (knownAt s.RIP) cc := by rw [h.ip]; exact reads
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    cc op cond (bootPin r) (cut.cov.mono h.lt) h.before.user h.user h.event
    h.before.clear h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project flags)

theorem at16ab (cut : Horizon r k t) (step : CondStep) : ExecutesSite r t 0x16ab :=
  cmovSite (i := 0x16ab) cut step 2 [0x48,0x0f,0x42,0xc8]
    (Ops.pinned16ab (σ := Slot.Mem) (by decide))
    (.cmov64 0x48 0xc8 (by decide) (by decide))

theorem at16ef (cut : Horizon r k t) (step : CondStep) : ExecutesSite r t 0x16ef :=
  cmovSite (i := 0x16ef) cut step 7 [0x0f,0x47,0xc2]
    (Ops.pinned16ef (σ := Slot.Mem) (by decide)) (.cmov32 0xc2 (by decide))

theorem at16f5 (cut : Horizon r k t) (step : CondStep) : ExecutesSite r t 0x16f5 :=
  cmovSite (i := 0x16f5) cut step 8 [0x0f,0x48,0xc2]
    (Ops.pinned16f5 (σ := Slot.Mem) (by decide)) (.cmov32 0xc2 (by decide))

private theorem branchSite (cut : Horizon r k t) (step : JccRel8Step)
    (cc : BitVec 4) (disp : BitVec 8) (pin : Slice image i (jccOpcode8 cc :: immBytes 8 disp))
    (reads : KnownCondition (knownAt (pcAt i)) cc := by intro f; cases f <;> decide)
    (target : (branchTarget (pcAt i) 2 (disp.signExtend 64)).toNat < Virtual.ceiling := by decide)
    (len : siteLength i = (jccOpcode8 cc :: immBytes 8 disp).length := by rfl)
    (flags : Enough 0 (liveOut i) := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin len
  subst bytes
  have cond : KnownCondition (knownAt s.RIP) cc := by rw [h.ip]; exact reads
  have out := step (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    cc disp cond (fun _ => by rw [h.ip]; exact target)
    (bootPin r) (cut.cov.mono h.lt) h.before.user h.user h.event
    h.before.clear h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project flags)

theorem at16b7 (cut : Horizon r k t) (step : JccRel8Step) : ExecutesSite r t 0x16b7 :=
  branchSite (i := 0x16b7) cut step 4 0x3f (Ops.pinned16b7 (σ := Slot.Mem) (by decide))

theorem at16bc (cut : Horizon r k t) (step : JccRel8Step) : ExecutesSite r t 0x16bc :=
  branchSite (i := 0x16bc) cut step 6 0x3a (Ops.pinned16bc (σ := Slot.Mem) (by decide))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvBlock.Routine
