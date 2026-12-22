import Harness.Proofs.ProcessTransportSendSitesSteps
import Harness.Proofs.ProcessSlotJumpSpec
import Harness.Proofs.ProcessSlotCallSpec
import Harness.Proofs.ProcessSlotCondSpec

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

theorem conditional (p : Horizon r k t) (run : JccRel8Step) (cc : BitVec 4) (disp : BitVec 8)
    (pin : Slice image i (jccOpcode8 cc :: immBytes 8 disp))
    (size : siteLength i = (jccOpcode8 cc :: immBytes 8 disp).length := by rfl)
    (flags : KnownCondition (knownAt (pcAt i)) cc := by
      intro f hf
      cases f <;> revert hf <;> decide)
    (target : (branchTarget (pcAt i) 2 (disp.signExtend 64)).toNat < Virtual.ceiling := by decide)
    (live : Enough 0 (liveOut i) := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) (known := knownAt s.RIP)
    cc disp (by rw [h.ip]; exact flags) (fun _ => by rw [h.ip]; exact target)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code
    h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project live)

theorem jump (p : Horizon r k t) (run : JmpRel32Step) (disp : BitVec 32)
    (pin : Slice image i (0xe9 :: immBytes 32 disp))
    (size : siteLength i = (0xe9 :: immBytes 32 disp).length := by rfl)
    (target : (branchTarget (pcAt i) 5 (disp.signExtend 64)).toNat < Virtual.ceiling := by decide)
    (live : Enough 0 (liveOut i) := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) (known := knownAt s.RIP)
    disp (by rw [h.ip]; exact target)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code
    h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project live)

theorem invoke (p : Horizon r k t) (run : CallRelStep) (disp : BitVec 32)
    (pin : Slice image i (encodeCallRel32 disp))
    (size : siteLength i = (encodeCallRel32 disp).length := by rfl)
    (access : siteAccess i = .push := by rfl)
    (target : (branchTarget (pcAt i) 5 (disp.signExtend 64)).toNat < Virtual.ceiling := by decide)
    (live : Enough 0 (liveOut i) := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have ok := h.operand
  rw [access] at ok
  have operand : OperandBytes s (pushAddr s) 8 := ok
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) (known := knownAt s.RIP)
    disp
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.root h.before.mapped h.ready h.before.agree h.code
    (by rw [h.ip]; exact target) ⟨rfl,operand.perms.2⟩ h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project live)

theorem at419 (p : Horizon r k t) (run : JccRel8Step) : ExecutesSite r t 0x419 :=
  conditional p run (i := 0x419) 2 0x22 (Ops.pinned419 (σ := Slot.Mem) (by decide))

theorem at438 (p : Horizon r k t) (run : JmpRel32Step) : ExecutesSite r t 0x438 :=
  jump p run (i := 0x438) 0x2f9 (Ops.pinned438 (σ := Slot.Mem) (by decide))

theorem at477 (p : Horizon r k t) (run : CallRelStep) : ExecutesSite r t 0x477 :=
  invoke p run (i := 0x477) 0xfffffba3 (Ops.pinned477 (σ := Slot.Mem) (by decide))

theorem at48f (p : Horizon r k t) (run : CallRelStep) : ExecutesSite r t 0x48f :=
  invoke p run (i := 0x48f) 0xfffffb8b (Ops.pinned48f (σ := Slot.Mem) (by decide))

theorem at525 (p : Horizon r k t) (run : JccRel8Step) : ExecutesSite r t 0x525 :=
  conditional p run (i := 0x525) 2 0xe7 (Ops.pinned525 (σ := Slot.Mem) (by decide))

theorem at52d (p : Horizon r k t) (run : JccRel8Step) : ExecutesSite r t 0x52d :=
  conditional p run (i := 0x52d) 2 0x15 (Ops.pinned52d (σ := Slot.Mem) (by decide))

theorem at542 (p : Horizon r k t) (run : JccRel8Step) : ExecutesSite r t 0x542 :=
  conditional p run (i := 0x542) 7 0xf0 (Ops.pinned542 (σ := Slot.Mem) (by decide))

theorem at612 (p : Horizon r k t) (run : JccRel8Step) : ExecutesSite r t 0x612 :=
  conditional p run (i := 0x612) 4 0xa (Ops.pinned612 (σ := Slot.Mem) (by decide))

theorem at625 (p : Horizon r k t) (run : JccRel8Step) : ExecutesSite r t 0x625 :=
  conditional p run (i := 0x625) 4 0x33 (Ops.pinned625 (σ := Slot.Mem) (by decide))

theorem at637 (p : Horizon r k t) (run : CallRelStep) : ExecutesSite r t 0x637 :=
  invoke p run (i := 0x637) 0xfffff9e3 (Ops.pinned637 (σ := Slot.Mem) (by decide))

theorem at695 (p : Horizon r k t) (run : JccRel8Step) : ExecutesSite r t 0x695 :=
  conditional p run (i := 0x695) 2 0xe1 (Ops.pinned695 (σ := Slot.Mem) (by decide))

theorem at69a (p : Horizon r k t) (run : JccRel8Step) : ExecutesSite r t 0x69a :=
  conditional p run (i := 0x69a) 4 0xb (Ops.pinned69a (σ := Slot.Mem) (by decide))

theorem at6ac (p : Horizon r k t) (run : JccRel8Step) : ExecutesSite r t 0x6ac :=
  conditional p run (i := 0x6ac) 2 0x12 (Ops.pinned6ac (σ := Slot.Mem) (by decide))

theorem at6be (p : Horizon r k t) (run : JccRel8Step) : ExecutesSite r t 0x6be :=
  conditional p run (i := 0x6be) 7 0xf3 (Ops.pinned6be (σ := Slot.Mem) (by decide))

theorem at6d9 (p : Horizon r k t) (run : JccRel8Step) : ExecutesSite r t 0x6d9 :=
  conditional p run (i := 0x6d9) 5 0x9 (Ops.pinned6d9 (σ := Slot.Mem) (by decide))

theorem at6db (p : Horizon r k t) (run : CallRelStep) : ExecutesSite r t 0x6db :=
  invoke p run (i := 0x6db) 0xbca (Ops.pinned6db (σ := Slot.Mem) (by decide))

theorem at6e2 (p : Horizon r k t) (run : JccRel8Step) : ExecutesSite r t 0x6e2 :=
  conditional p run (i := 0x6e2) 4 0x6d (Ops.pinned6e2 (σ := Slot.Mem) (by decide))

theorem at6ef (p : Horizon r k t) (run : CallRelStep) : ExecutesSite r t 0x6ef :=
  invoke p run (i := 0x6ef) 0x7f2 (Ops.pinned6ef (σ := Slot.Mem) (by decide))

theorem at6f7 (p : Horizon r k t) (run : JccRel8Step) : ExecutesSite r t 0x6f7 :=
  conditional p run (i := 0x6f7) 4 0x29 (Ops.pinned6f7 (σ := Slot.Mem) (by decide))

theorem at6ff (p : Horizon r k t) (run : JccRel8Step) : ExecutesSite r t 0x6ff :=
  conditional p run (i := 0x6ff) 7 0x8 (Ops.pinned6ff (σ := Slot.Mem) (by decide))

theorem at707 (p : Horizon r k t) (run : JccRel8Step) : ExecutesSite r t 0x707 :=
  conditional p run (i := 0x707) 4 0xcd (Ops.pinned707 (σ := Slot.Mem) (by decide))

theorem at70d (p : Horizon r k t) (run : JccRel8Step) : ExecutesSite r t 0x70d :=
  conditional p run (i := 0x70d) 5 0x36 (Ops.pinned70d (σ := Slot.Mem) (by decide))

theorem at71d (p : Horizon r k t) (run : JmpRel32Step) : ExecutesSite r t 0x71d :=
  jump p run (i := 0x71d) 0xfffffd00 (Ops.pinned71d (σ := Slot.Mem) (by decide))

theorem at74c (p : Horizon r k t) (run : JmpRel32Step) : ExecutesSite r t 0x74c :=
  jump p run (i := 0x74c) 0xfffffcd1 (Ops.pinned74c (σ := Slot.Mem) (by decide))

theorem at758 (p : Horizon r k t) (run : JmpRel32Step) : ExecutesSite r t 0x758 :=
  jump p run (i := 0x758) 0xfffffcc5 (Ops.pinned758 (σ := Slot.Mem) (by decide))

theorem at5f6 (p : Horizon r k t) (run : CondStep) : ExecutesSite r t 0x5f6 := by
  intro j s u bytes h
  have pin : Slice image 0x5f6 [0x48,0x0f,0x43,0xcf] :=
    Ops.pinned5f6 (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have flags : KnownCondition (knownAt s.RIP) 3 := by
    rw [h.ip]
    intro f hf
    cases f <;> revert hf <;> decide
  have out := run (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    3 (.cmov64 0x48 0xcf (by decide) (by decide)) flags
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Sender
