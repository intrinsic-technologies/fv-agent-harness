import Harness.Proofs.ProcessTransportAppFinishJournalSteps
import Harness.Proofs.ProcessTransportAppFinishRun
import Harness.Proofs.ProcessTransportConnectJournalSpec
import Harness.Proofs.Guarantees.ReplyHistoryJournalClock

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppFinish
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n m t : Nat} {cfg : FilterConfig} {z : Socket}
    {s u v : Slot.CPU} {vs : List Word}

open Kernel.Spec.Execution
attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state
variable {start : Nat}

abbrev journalMode (start : Nat) (r : KernelRun) (k t : Nat) (cfg : FilterConfig) : Mode where
  stack _ := True
  cut := JournalCut r start t
  visit n z s := JournalLinked start r k n t cfg z s
  active n z s := ∃ peer, JournalSession start r k n t cfg z peer s

theorem journalDriver (offline : JournalOfflineCalls) (online : JournalOnlineCalls)
    (clock : AppRead.JournalClock) (close : FinishCloseJournal)
    {ed : JobChannel.Controller.Edition}
    (pin : PinnedRun r ed) (p : Horizon r k t) (first : FirstUser r.state k)
    (view : ViewAt r k t) (lib : TlsLibraryContractAt r t) (key : Main.bootKey r k ≠ none)
    (forms : ExecutesForms r t) :
    Driver (journalMode start r k t cfg) cfg := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro n z s link
    change JournalLinked start r k n t cfg z s at link
    exact link.reach
  · rintro n z s ⟨peer,sess⟩
    exact waitOfNetwork sess.link.reach sess.online sess.network
  · intro n z s u link path diff
    rcases JournalLinked.serviceWalk link p view forms path.journal with
      cut | ⟨m,le,last,stuck⟩
    · exact .inl cut
    exact .inr ⟨m,Nat.lt_of_le_of_ne le (fun eq => diff (congrArg (·.RIP) (stuck eq))),last⟩
  · intro n z s u link _ path _ same diff
    rcases JournalLinked.serviceWalk link p view forms (toJournalRoute path) with
      cut | ⟨m,le,last,stuck⟩
    · exact .inl cut
    have lt := Nat.lt_of_le_of_ne le (fun eq => diff (congrArg (·.RIP) (stuck eq)))
    refine .inr ⟨m,lt,last,?_⟩
    rintro ⟨peer,sess⟩
    exact ⟨peer,preserveJournal sess view last same⟩
  · rintro n z s vs ⟨peer,sess⟩ point _
    obtain ⟨x,call,edge⟩ := requestClock point
    rcases clock (d := 0) (j := 0x1840) sess.link p view forms point.toFrame call edge
        (by decide) (by decide) (by decide) with cut | ⟨m,b,c,u,value,lt,last,_,_,_,_,ans⟩
    · exact .inl cut
    obtain ⟨pu,save,same⟩ := resumeClock (r := r) (k := k) (t := t) point ans
    exact .inr ⟨m,u,lt,last,⟨peer,preserveJournal sess view last same⟩,pu,save⟩
  · rintro n z s u v vs ⟨peer,sess⟩ _ entry _ _
    rcases entry.journalEntry sess.link p view forms first key with cut | ⟨i,li,pre,live,outer⟩
    · exact .inl cut
    have active := preserveJournal sess view (fresh pre) entry.preserve
    rcases online (n := i) pin p view lib forms active
        (entry.point.push entry.push).1.mapped live outer with
      cut | ⟨m,y,q,w,lm,out,_,result,resumed,calls⟩
    · exact .inl (extendCut pre cut)
    have last := entry.journalReturn pre out.link lm result (by decide) resumed calls
    exact .inr ⟨m,y,w,by omega,last,waitOfNetwork last.reach out.online out.network,result⟩
  · intro n z s vs link point room wait _
    change JournalLinked start r k n t cfg z s at link
    rcases close (d := 5) link p view forms point (link.backed view) room wait with
      cut | ⟨m,u,y,lt,last,conn,idle,_,_,pu,delta,flags,sp,kept⟩
    · exact .inl cut
    exact .inr ⟨m,y,u,lt,last,conn.socket,idle,pu,sp,delta,kept,flags⟩
  · intro n z s u v vs call back f link entry safe _
    rcases entry.journalEntry link p view forms first key with cut | ⟨i,li,pre,live,outer⟩
    · exact .inl cut
    rcases offline (n := i) pin p view lib forms (fresh pre) live outer safe with
      cut | ⟨m,w,lt,out,same,result,resumed,calls⟩
    · exact .inl (extendCut pre cut)
    have last := entry.journalReturn pre out lt result safe.1 resumed calls
    exact .inr ⟨m,w,by omega,last,same,result⟩

theorem journalWalk (offline : JournalOfflineCalls) (online : JournalOnlineCalls)
    (clock : AppRead.JournalClock) (close : FinishCloseJournal) : JournalWalk := by
  intro start r ed k n t cfg z s pin p first view lib key forms _ link point room verified live
  have d := journalDriver (start := start) (cfg := cfg) offline online clock close
    pin p first view lib key forms
  exact d.finish (n := n) (z := z) link point room verified live True.intro

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppFinish
