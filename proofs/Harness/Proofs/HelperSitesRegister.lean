import Harness.Proofs.HelperSites
import Harness.Proofs.ProcessTransportFormFlags
import Harness.Proofs.ProcessSlotRegAlu
import Harness.Proofs.ProcessSlotRegLogicSpec
import Harness.Proofs.ProcessSlotRegMoveSpec
import Harness.Proofs.ProcessSlotJumpSpec
import Harness.Proofs.ServiceElfOpsUlib

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HelperSites
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t : Nat}

theorem arithmetic (p : Horizon r k t) (alu : RegAluSteps)
    (i : Nat) {bs : List UInt8} {keep : Bool}
    (op : RegAlu bs keep) (pin : Slice image i bs)
    (flags : ∀ known, FlagSet (liveOut i) (regAluFlags keep known) := by
      intro known
      exact FlagSet.empty _)
    (size : siteLength i = bs.length := by rfl) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have out := alu (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    op (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out (flags _)

theorem logic (p : Horizon r k t) (logicStep : RegLogicSteps)
    (i : Nat) {bs : List UInt8}
    (op : ∀ (s : Slot.CPU) known, RegLogicEncoding known s bs (logicKnown known))
    (pin : Slice image i bs)
    (flags : ∀ known, FlagSet (liveOut i) (logicKnown known) := by
      intro known
      exact FlagSet.empty _)
    (size : siteLength i = bs.length := by rfl) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have out := logicStep (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (op s (knownAt s.RIP)) (bootPin r) (p.cov.mono h.lt) h.before.user h.user
    h.event h.before.clear h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out (flags _)

theorem setup (p : Horizon r k t) (moves : RegMove.Transport)
    (i : Nat) {bs : List UInt8}
    (op : RegMove.Bytes bs) (pin : Slice image i bs)
    (size : siteLength i = bs.length := by rfl)
    (dead : Enough 0 (liveOut i) := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have out := moves op (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project dead)

theorem branch (p : Horizon r k t) (jcc : JccRel8Step) (i : Nat) (cc : BitVec 4)
    (disp : BitVec 8) (pin : Slice image i (jccOpcode8 cc :: immBytes 8 disp))
    (size : siteLength i = (jccOpcode8 cc :: immBytes 8 disp).length := by rfl)
    (reads : KnownCondition (knownAt (pcAt i)) cc := by
      intro f h
      cases f <;> revert h <;> decide)
    (target : (branchTarget (pcAt i) 2 (disp.signExtend 64)).toNat < Virtual.ceiling := by decide)
    (preserved : Enough (needed (pcAt i)) (liveOut i) := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have out := jcc (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u) (known := knownAt s.RIP)
    cc disp (by rw [h.ip]; exact reads) (fun _ => by rw [h.ip]; exact target)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  refine SiteOutput.ofAfter out ?_
  intro bit hit
  rw [h.ip]
  exact preserved.bit hit

theorem jump (p : Horizon r k t) (jmp : JmpRel8Step) (i : Nat)
    (disp : BitVec 8) (pin : Slice image i (0xeb :: immBytes 8 disp))
    (size : siteLength i = ((0xeb : UInt8) :: immBytes 8 disp).length := by rfl)
    (target : (branchTarget (pcAt i) 2 (disp.signExtend 64)).toNat < Virtual.ceiling := by decide)
    (dead : Enough 0 (liveOut i) := by decide) : ExecutesSite r t i := by
  intro j s u bytes h
  have eq := h.bytes pin size
  subst bytes
  have out := jmp (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    disp (by rw [h.ip]; exact target)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project dead)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HelperSites
