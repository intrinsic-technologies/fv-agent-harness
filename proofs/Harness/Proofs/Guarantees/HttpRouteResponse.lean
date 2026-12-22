import Harness.Proofs.Guarantees.HttpRouteWrites
import Harness.Proofs.Guarantees.HttpRouteParser
import Harness.Proofs.HighHttpTrace

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ServiceObservable.HttpRoute

open Harness.Spec.Headline Harness.Proofs.Headline.Transport
open Harness.Spec.ServiceSecurity (setupOrder confirmation)
open JobChannel (Bytes)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

theorem responsePhase {r : KernelRun} {k n m i : Nat} {key wire : Bytes}
    {earlier : List TlsExchange} {hs bs : List TlsWrite} {root s : Slot.CPU}
    {z : Socket} {peer : Peer}
    (response : HighHttp.ResponseTrace (parserJournal r k (k+n) (AppWalk.config r k)))
    (h : Outgoing r k m i key wire earlier (bs.reverse ++ hs.reverse))
    (first : PaidWrites r (k+m) (Http.header key wire.length) hs [])
    (last : PaidWrites r (k+m) wire bs [])
    (session : JournalSession (k+i) r k i (k+n) (AppWalk.config r k) z peer s)
    (input : Http.Cpu.ResponseInput s (pcAt 0x1bd6)) :
    Outcome r k n m key wire earlier root ∨
      ∃ j y q u x raw, i < j ∧ JournalSession (k+j) r k j (k+n) (AppWalk.config r k) y q u ∧
        HighHttp.Result s u raw ∧ PostCalls r (k+m) (k+j) ∧
        BeforeCleanup r k m j key wire earlier x raw := by
  have visit : (parserJournal r k (k+n) (AppWalk.config r k)).visit i z s := ⟨peer,session⟩
  rcases response visit trivial input with
    ⟨ds,reads,calls⟩ | ⟨j,y,u,blocks,lt,⟨q,next⟩,_,⟨ds,reads,joined,calls⟩,result,used⟩
  · obtain ⟨x,record,tick,body,order,_⟩ := readOrder h.record first last reads
    have le := Nat.le_trans h.lower (Nat.le_of_add_le_add_left session.link.bound)
    have current : Current r k n (k+m) key wire earlier := ⟨x,record,tick,body,order⟩
    exact .inl (current.stop le (.ofLive (h.calls.append calls)))
  · obtain ⟨x,parsed⟩ := beforeCleanupOfReads h.lower h.record first last reads joined used
    exact .inr ⟨j,y,q,u,x,Http.response blocks,lt,next,result,h.calls.append calls,parsed⟩

end Harness.Proofs.ServiceObservable.HttpRoute
