import Harness.Proofs.AppWalkJournalExit
import Harness.Proofs.Guarantees.OnlineHistorySentSpec
import Harness.Proofs.ProcessServiceCallsBoundary
import Harness.Proofs.ProcessServiceCallsExit
import Harness.Proofs.ServiceObservable

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppWalk
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Spec.Headline
open _root_.Harness.Spec.Runtime (large)
open _root_.Harness.Proofs.ServiceObservable
open JobChannel.Gate JobChannel.CoreTransfer
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k i j t : Nat} {s : Slot.CPU}

structure Exiting (r : KernelRun) (i t : Nat) (s : Slot.CPU) : Prop where
  step : ∀ j, i ≤ j → j < t → User r.state j 0 →
    Boundary r j s ∧ ¬ User r.state (j+1) 0 ∧
      (Call large r.state 0 j → Away r.state 0 j (t+1))
  final : User r.state t 0 → Boundary r t s

theorem exiting (observe : ServiceTrace.Dispatch) (p : Horizon r k t)
    (view : ViewAt r k t) (dispatch : Dispatches r k t) (lo : k ≤ i) (hi : i ≤ t)
    (before : Boundary r i s) (here : Http.Cpu.At s 0x1b) (number : gpr s 0 = 25) :
    Exiting r i t s := by
  rcases observe p view dispatch (codeAt here Ops.pinned1b) lo hi before with
    ⟨retry,cut⟩ | ⟨j,ij,_,retry,lt,atJ,entry,gap | ⟨l,le,ret,_⟩⟩
  · refine ⟨?_,cut⟩
    intro u low high user
    obtain ⟨b,other,away,_⟩ := retry u low high user
    exact ⟨b,away,fun call => (other call).elim⟩
  · refine ⟨?_,fun user => (gap t lt (by omega) user).elim⟩
    intro u low high user
    rcases Nat.lt_trichotomy u j with early | rfl | late
    · obtain ⟨b,other,away,_⟩ := retry u low early user
      exact ⟨b,away,fun call => (other call).elim⟩
    · exact ⟨atJ,gap _ (by omega) (by omega),fun _ => gap⟩
    · exact (gap u late (by omega) user).elim
  · have nr := atJ.number (i := 25) number
    have ended := view.exit 0 j (by omega) (by omega) entry.call nr
    exact (ended l ret.next.order (by omega) ret.next.stop ret.next.same).elim

theorem Exiting.miss (h : Exiting r i t s) (lo : i ≤ j) (hi : j < t) (off : Nat) :
    serviceArrival r j off = false := by
  apply Bool.eq_false_iff.mpr
  intro arrival
  obtain ⟨a,b,_⟩ := arrival_iff.mp arrival
  exact (h.step j lo hi (serviceUser_iff.mp a)).2.1 (serviceUser_iff.mp b)

theorem Exiting.quiet (h : Exiting r i t s) : JournalQuiet r i t := by
  intro u lo hi
  exact ⟨h.miss lo hi _,h.miss lo hi _,h.miss lo hi _,h.miss lo hi _⟩

theorem Exiting.calls (h : Exiting r i t s) (number : gpr s 0 = 25) : PostCallsExit r i t := by
  intro u lo hi call
  have b := (h.step u lo hi ⟨call.1,call.2.1⟩).1
  exact List.mem_cons.mpr (.inl (b.number (i := 25) number))

theorem journalExit (observe : ServiceTrace.Dispatch) (sent : OnlineHistory.SentQuiet) :
    JournalExit := by
  intro r k n t s p view dispatch bound before here number
  have h := exiting observe p view dispatch (Nat.le_add_right _ _) bound before here number
  obtain ⟨_,history,_⟩ := view.pipes
  refine ⟨h.quiet,sent (n := t-k) p.kernel (p.cov.mono (by omega)) history (by omega)
    (Nat.le_refl _) before.user ?_⟩
  intro u lo hi
  exact (h.calls number).noWrite u lo (by omega)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppWalk
