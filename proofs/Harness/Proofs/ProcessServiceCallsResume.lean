import Harness.Proofs.ProcessServiceCallsPrior
import Harness.Proofs.ProcessScrubRead
import Harness.Proofs.ProcessTransportCursorDispatch
import Harness.Proofs.Guarantees.ScheduledCore
import Kernel.Proofs.ClockCall.Physical
import Kernel.Proofs.ProcessBoundary
import Harness.Proofs.ProcessPinned
import Kernel.Proofs.ProcessSwitchAnswerReturns
import Kernel.Proofs.ProcessSwitchBoundary
import Kernel.Proofs.ProcessSwitchServiceReturn

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceTrace
open _root_.Harness.Proofs.Headline (PinnedSchedule)
open _root_.Harness.Spec.Runtime (large)
open _root_.Kernel.Spec.Guarantees.ProcessView (Call Next nr)
open _root_.Kernel.Proofs.Direct.ProcessSwitch (ImageCuts ServiceResumeAt ServiceCallResume resumeCases)

def TokenMapped (r : KernelRun) (j : Nat) : Prop :=
  ∀ d < 1024, ∃ p, _root_.Kernel.Spec.PageTable.userByteAddress (r.state j).cpu.external 0
    ((r.state j).cpu.GPR[7].toNat + d) true p

theorem tokenArea : Slot.Area Launch.Machine.keyAddr 1024 :=
  .inl ⟨by decide,by decide⟩

theorem tokenMapped {r : KernelRun} {j : Nat} {s : Slot.CPU}
    (pre : Boundary r j s) (dest : (r.state j).cpu.GPR[7] = Launch.Machine.keyAddr) :
    TokenMapped r j := by
  intro d lt
  rw [dest]
  exact ⟨_,pre.mapped _ (tokenArea.span d lt)⟩

/-- Register, SIMD and frame facts for the actual service read. This precedes
construction of the service view and hence cannot assume that view. -/
def TokenResume : Prop :=
  ∀ {r : KernelRun} {k j l : Nat}, _root_.Kernel.Spec.Guarantees.FirstUser r.state k →
    k ≤ j → r.Covered l → Next r.state 0 j l → Call large r.state 0 j →
    nr r.state j = 36 → TokenMapped r j →
    ServiceCallResume r.state 0 j l

theorem viewFromSchedule (sched : PinnedSchedule)
    (clock : _root_.Kernel.Proofs.Direct.ClockCall.History)
    (cuts : ImageCuts) (token : TokenResume) : ViewFromPrior := by
  intro r ed k t pin cov first kt earlier
  have bound := Nat.add_sub_of_le kt
  have covered : r.Covered (k + (t-k)) := by rw [bound]; exact cov
  refine ⟨(sched r ed pin k (t-k) first covered).view, ?_, ?_, ?_⟩
  · intro i j _ hi user
    exact _root_.Kernel.Proofs.Direct.ProcessBoundary.backed (bootPin r) (covered.mono hi) user
  · intro i j l lo hi call next num
    exact clock r.world r.env r.signals r.initial (bootPin r)
      k (t-k) first covered i j l lo hi
      (by rw [_root_.Kernel.Proofs.Direct.pin_eq_pinned]; exact call) next num
  · intro j l kj hi next
    rcases Nat.eq_or_lt_of_le (show j+1 ≤ l from next.order) with now | delayed
    · exact Or.inl now.symm
    have covL : r.Covered l := covered.mono hi
    rcases resumeCases (bootPin r) covL next with full | ⟨call,_⟩
    · have result := ServiceResumeAt.ofFull full
      rw [_root_.Kernel.Proofs.Direct.pin_eq_pinned] at result
      exact result
    have actual : Call large r.state 0 j := by
      rw [_root_.Kernel.Proofs.Direct.pin_eq_pinned] at call
      exact call
    have prior := earlier (j+1) (Nat.le.step kj)
      (Nat.lt_of_lt_of_le delayed (Nat.le_trans hi (Nat.le_of_eq bound))) j kj (Nat.lt_succ_self _)
    refine Or.inr (Or.inr ⟨actual,?_⟩)
    obtain ⟨s,pre,dst⟩ := prior.destination actual
    rcases prior.calls actual with ordinary | ⟨num,_,dest,_⟩
    · exact ImageCuts.serviceReturn cuts (bootPin r) first kj covL next call ordinary
        (dst.readMapped pre)
    · exact token first kj covL next actual num (tokenMapped pre dest)

theorem viewFromImages (sched : PinnedSchedule) (cuts : ImageCuts) (token : TokenResume) : ViewFromPrior := by
  have returns : ∀ {w e sig b},
      _root_.Kernel.Spec.Guarantees.Booted _root_.Kernel.Proofs.Direct.pin w e b →
      _root_.Kernel.Proofs.Direct.ProcessSwitch.AnswerReturns w e sig b := by
    intro w e sig b _
    exact ImageCuts.answerReturns cuts
  have clock : _root_.Kernel.Proofs.Direct.ClockCall.History :=
    _root_.Kernel.Proofs.Direct.ClockCall.ofReturns (@returns)
  exact @viewFromSchedule sched clock cuts token

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceTrace
