import Harness.Proofs.ProcessTransportAppEntryTurn
import Harness.Proofs.ProcessTransportCursorJournalWalk
import Harness.Proofs.Guarantees.ReplyHistoryJournalClock

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry
open JobChannel.Startup JobChannel.Gate JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.Harness.Proofs.Headline.Transport (Socket)
open _root_.Harness.Proofs.ServiceObservable (JournalQuiet)
open Kernel.Spec.PacketFilter (FilterConfig)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {start k t : Nat} {s u : Slot.CPU}

theorem journalClockRules (sample : AppRead.JournalClock)
    (start : Nat) (cfg : FilterConfig) (z : Socket) (cut : Horizon r k t)
    (view : ViewAt r k t) (forms : ExecutesForms r t) :
    ClockRules r k t (fun n s => JournalLinked start r k n t cfg z s)
      (JournalQuiet r start t ∧ PostCalls r start t)
      (fun _ m => JournalQuiet r start (k+m) ∧ PostCalls r start (k+m)) := by
  refine ⟨fun _ h => h,?_,?_⟩
  · intro n a b link path safe
    rcases link.walkQuiet cut (cut.simulates view forms) path.walk safe.1 with done | ⟨m,le,last,_⟩
    · exact .inl done
    exact .inr ⟨m,le,last,last.quiet,last.calls⟩
  · intro n i j d a x vs link frame call enter target safe other final _ _
    rcases sample (d := d) link cut view forms frame call enter.service target safe ⟨other,final.1⟩
      with done | ⟨m,p,q,b,value,lt,last,_,ask,_,resp,back⟩
    · exact .inl done
    exact .inr ⟨m,p,q,b,value,lt,last,⟨last.quiet,last.calls⟩,ask,resp,back.toClockBack⟩

theorem turnJournal (sample : AppRead.JournalClock) :
    TurnJournal := by
  intro start r k n t cfg z s cut view forms link point write
  rcases turnWith (journalClockRules sample start cfg z cut view forms).forTurn link point write
    with done | ⟨m,u,value,lt,last,reply,same,_⟩
  · exact .inl done
  exact .inr ⟨m,u,value,lt,last,reply,same⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry
