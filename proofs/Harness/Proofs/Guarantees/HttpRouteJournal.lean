import Harness.Proofs.Guarantees.HttpRouteLink
import Harness.Proofs.Guarantees.HttpRouteReadTrace
import Harness.Proofs.HighLinesGetLine
import Harness.Proofs.HighLinesTake
import Harness.Proofs.ProcessTransportServiceJournal

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ServiceObservable.HttpRoute

open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Startup (pcAt)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

private theorem parserPath {s u : Slot.CPU} (path : CertWalk s u) :
    JournalTarget u.RIP → JournalRoute s u := by
  induction path with
  | nil => exact fun _ => .nil _
  | cons edge tail ih => exact fun last => .cons edge.service (tail.source last) (ih last)

variable {r : KernelRun} {k n i j : Nat}

private theorem still (n : Nat) (le : i ≤ j) (silent : JournalQuiet r (k+i) (k+j))
    (calls : PostCalls r (k+i) (k+j)) :
    (parserJournal r k (k+n) (AppWalk.config r k)).span i j [] := by
  have order := Nat.add_le_add_left le k
  have quiet : ReplyHistory.Quiet r (k+i) (k+j) := by
    intro u lo hi
    have h := silent u lo hi
    exact ⟨h.read,h.post⟩
  exact ⟨[],ReadSpan.quiet order silent,ReplyHistory.Joined.quiet order quiet,calls⟩

theorem parserOrdinary (run : HighMain.Run r k (k+n)) :
    HighHttp.Ordinary (parserJournal r k (k+n) (AppWalk.config r k)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    exact still (r := r) (k := k) n (Nat.le_refl i) (fun _ lo hi => by omega) PostCalls.empty
  · exact (by decide : JournalTarget (pcAt 0x1bd6))
  · intro a b path last
    exact path.source last
  · intro a b i z visit path same last
    obtain ⟨peer,session⟩ := visit
    rcases session.link.serviceWalk run.horizon run.view run.forms (parserPath path last) with
      ⟨silent,calls⟩ | ⟨j,le,link,zero⟩
    · exact .inl ⟨[],ReadSpan.quiet session.link.bound silent,calls⟩
    · have next := preserveSession session run (restart link) same
      exact .inr ⟨j,le,zero,⟨peer,next⟩,still n le link.quiet link.calls⟩

theorem parserTrace (parse : HighHttp.Parser) (read : AppRead.JournalWalk)
    (run : HighMain.Run r k (k+n)) (keyed : Main.bootKey r k ≠ none) :
    HighHttp.ResponseTrace (parserJournal r k (k+n) (AppWalk.config r k)) := by
  have ordinary := parserOrdinary run
  have paths : HighLines.Ordinary (parserJournal r k (k+n) (AppWalk.config r k)) := ⟨ordinary.walk⟩
  have byte : HighLines.TakeTrace (parserJournal r k (k+n) (AppWalk.config r k)) :=
    HighLines.takeTrace paths (readTrace read run keyed)
  intro i z s visit can input
  exact HighHttp.responseTrace parse ordinary (HighLines.getLineTrace paths byte) byte visit can input

end Harness.Proofs.ServiceObservable.HttpRoute
