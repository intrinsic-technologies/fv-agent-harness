import Harness.Proofs.ProcessTransportAppHandshakeStart
import Harness.Proofs.ProcessTransportAppHandshakeJournalCalls
import Harness.Proofs.Guarantees.AuthorizeSetup

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppHandshake
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ServiceObservable (JournalQuiet setupAppend)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {ed : JobChannel.Controller.Edition} {k t : Nat}

private def journalFlow (strcmp : HighStrcmp) (start : Nat) (cfg : FilterConfig) (walk : AppSend.JournalWalk)
    (step : AppSend.JournalStep) (clock : AppRead.JournalClock) (invoke : JournalOnlineCalls)
    (pin : PinnedRun r ed) (p : Horizon r k t) (view : ViewAt r k t)
    (lib : TlsLibraryContractAt r t) (key : Main.bootKey r k ≠ none)
    (forms : ExecutesForms r t) : Flow where
  live := RecordedSession start r k t cfg
  ready := fun _ _ => True
  fresh := fun _ => trivial
  keep := fun _ _ => trivial
  cut := JournalQuiet r start t ∧ PostCallsExit r start t
  seen := fun n m ops => tlsSetupBefore r (k+m+1) (k+n) ops
  empty := fun _ => trivial
  append := by
    intro n l m ops more nl lm first second
    exact setupAppend first second (by omega) (by omega)
  move := fun h path _ same _ => h.move walk p view forms path same
  compare := by
    intro n z s bs h state data bound
    obtain ⟨v,q,⟨u,enter,body⟩,same,d,eq⟩ := compareName strcmp state data bound
    rcases h.compare walk p view forms enter body q.rip same with cut | ⟨m,le,last⟩
    · exact .inl cut
    exact .inr ⟨m,v,le,last,fun _ => trivial,q,d,eq⟩
  clock := by
    intro n z s h _ state
    rcases h.clock clock p view forms state with cut | ⟨m,v,lt,last,q,d⟩
    · exact .inl cut
    exact .inr ⟨m,v,lt,last,trivial,q,d⟩
  invoke := by
    intro n z s a u i j op h _ c
    rcases h.invoke c walk step invoke pin p view lib key forms with
      cut | ⟨m,y,v,lt,last,result,record⟩
    · exact .inl cut
    exact .inr ⟨m,y,v,lt,last,result,record,fun _ => trivial⟩

theorem journalWalk (walk : AppSend.JournalWalk) (step : AppSend.JournalStep)
    (clock : AppRead.JournalClock) (invoke : JournalOnlineCalls) (strcmp : HighStrcmp) :
    JournalWalk := by
  intro r ed start k n t cfg z s pin p view lib key forms _ link state pending result
  let f := journalFlow strcmp start cfg walk step clock invoke pin p view lib key forms
  have jump : ∀ {b i}, AppSend.Path s b i → gpr b = gpr s → s.RIP ≠ b.RIP →
      (JournalQuiet r start t ∧ PostCallsExit r start t) ∨
      ∃ j, n < j ∧ JournalLinked start r k j t cfg z b := by
    intro b i path _ moves
    rcases walk link p view forms path.clean with cut | ⟨m,le,last,eq⟩
    · exact .inl ⟨cut.1,.ofLive cut.2⟩
    exact .inr ⟨m,Nat.lt_of_le_of_ne le (fun same =>
      moves (congrArg (fun x : Slot.CPU => x.RIP) (eq same))),last⟩
  rcases Flow.start (r := r) (k := k) (cfg := cfg) f
    (fun m y v => JournalLinked start r k m t cfg y v)
    (fun h => RecordedSession.link h) (fun h wait _ => RecordedSession.init h wait)
    jump state pending result with cut | ⟨m,y,v,ok,lt,last,out,record,branch⟩
  · exact .inl cut
  refine .inr ⟨m,y,v,ok,lt,last,out,record,?_⟩
  rcases branch with fail | ⟨zero,online,_⟩
  · exact .inl fail
  exact .inr ⟨zero,online⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppHandshake
