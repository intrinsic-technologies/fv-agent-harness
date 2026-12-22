import Harness.Proofs.ProcessScrubTrace
import Harness.Proofs.ProcessServiceCallsStages
import Harness.Proofs.ProcessTransportCursorDispatch
import Harness.Proofs.ProcessSlotServiceLaunch
import Kernel.Proofs.ProcessSwitchServiceResume
import Kernel.Proofs.ProcessUserTables

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Segment
open _root_.Harness.Spec.Headline
open _root_.Harness.Spec.Runtime (large)
open _root_.Harness.Proofs.ProcessSlotTransport (WindowMapped slotByte)
open _root_.Harness.Proofs.ServiceObservable (serviceUser_iff)
open Kernel.Spec.Guarantees (TraceStates)
open Kernel.Spec.Guarantees.ProcessView (User Away Next Call nr Frame output)
open Kernel.Proofs.Direct.ProcessSwitch (ServiceCallResume)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

private theorem lastVisit {s : TraceStates} {k j : Nat} (start : User s k 0) (kj : k < j) :
    ∃ a, k ≤ a ∧ a < j ∧ User s a 0 ∧ Away s 0 a j := by
  classical
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases now : User s j 0
    · exact ⟨j,by omega,by omega,now,fun u lo hi => by omega⟩
    have earlier : k < j := by
      have ne : k ≠ j := fun eq => now (eq ▸ start)
      omega
    obtain ⟨a,lo,hi,user,gap⟩ := ih earlier
    refine ⟨a,lo,by omega,user,?_⟩
    intro u hu uj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ uj) with before | rfl
    · exact gap u hu before
    · exact now

private theorem callFrame {s : TraceStates} {a b : Nat} (resume : ServiceCallResume s 0 a b)
    (valid : nr s a ∈ [0,1,25,32,33,34,35,36]) :
    Frame 0 (s a) (s b) (output (s a) 0) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at valid
  rcases resume with ⟨_,_,frame⟩ | ⟨exec,_⟩
  · have noVM : nr s a ∉ [18,19,20] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    rw [ite_eq_right noVM] at frame
    exact frame
  · omega

theorem windowFromCalls {r : KernelRun} {k t : Nat}
    (kernel : JobChannel.HTTPS.Agent.Kernel) (cov : r.Covered t) (view : ViewAt r k t)
    (first : User r.state k 0) (mapped : WindowMapped Slot.pages 0 (r.state k).cpu.external)
    (allowed : ∀ a, k ≤ a → a+1 < t → Call large r.state 0 a →
      nr r.state a ∈ [0,1,25,32,33,34,35,36]) :
    ∀ j, k ≤ j → j ≤ t → User r.state j 0 →
      WindowMapped Slot.pages 0 (r.state j).cpu.external := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro kj jt user
    rcases Nat.eq_or_lt_of_le kj with rfl | kj
    · exact mapped
    obtain ⟨a,ka,aj,source,away⟩ := lastVisit first kj
    have prior := ih a aj ka (Nat.le_trans (Nat.le_of_lt aj) jt) source
    have here := cov.mono jt
    have next : Next r.state 0 a j :=
      ⟨source,aj,away,user,(servicePid kernel here user).trans
        (servicePid kernel (here.mono (Nat.le_of_lt aj)) source).symm⟩
    rcases view.serviceResume a j ka (by omega) next with adj | ⟨_,_,_,_,frame⟩ | ⟨call,restore⟩
    · subst j
      exact fun v hv => (_root_.Kernel.Proofs.Direct.ProcessBoundary.byteAddress
        (bootPin r) here source 0 v true (slotByte 0 v)).mpr (prior v hv)
    · exact fun v hv => (frame.mappings v true (slotByte 0 v)).mp (prior v hv)
    · have entered : Call large r.state 0 a := call
      have delayed : a+1 < j := by
        refine Nat.lt_of_le_of_ne (show a+1 ≤ j from aj) ?_
        intro eq
        subst j
        have ring := user.1
        rw [entered.2.2.1] at ring
        contradiction
      have frame := callFrame (s := r.state) restore
        (allowed a ka (Nat.lt_of_lt_of_le delayed jt) entered)
      exact fun v hv => (frame.mappings v true (slotByte 0 v)).mp (prior v hv)

theorem window {r : KernelRun} {k t j : Nat} (run : ServiceTrace.Run r k t)
    (lo : k ≤ j) (hi : j ≤ t) (user : serviceUser r j = true) :
    WindowMapped Slot.pages 0 (r.state j).cpu.external := by
  obtain ⟨_,pin⟩ := run.pin
  have launch := Slot.ProcessLaunch.serviceStartup (r := r) pin.1 run.first
  refine windowFromCalls run.horizon.kernel run.horizon.cov run.view launch.visit.1 launch.mapped
    ?_ j lo hi (serviceUser_iff.mp user)
  intro a ka atCut
  exact (run.earlier (a+1) (Nat.le_succ_of_le ka) atCut a ka (Nat.lt_succ_self _)).allowed

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Segment

namespace Harness.Proofs.ProcessScrub
open Harness.Spec.Headline
open Harness.Proofs.ProcessSlotTransport (WindowMapped)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Guarantees.ProcessView (User)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

theorem Observed.window (trace : Observed) (kernel : JobChannel.HTTPS.Agent.Kernel) :
    AtVisits fun r k t => ViewAt r k t →
      ∀ j, k ≤ j → j ≤ t → User r.state j 0 →
        WindowMapped Slot.pages 0 (r.state j).cpu.external := by
  intro r ed pinned k t first kt cov lib view
  have launch := Slot.ProcessLaunch.serviceStartup (r := r) pinned.1 first
  refine Segment.windowFromCalls kernel cov view launch.visit.1 launch.mapped ?_
  intro a ka atCut
  exact ((trace r ed pinned k t first kt cov lib).1 a ka
    (Nat.lt_trans (Nat.lt_succ_self _) atCut)).allowed

end Harness.Proofs.ProcessScrub
