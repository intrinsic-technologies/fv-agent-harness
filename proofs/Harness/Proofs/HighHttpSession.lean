import Harness.Proofs.HighHttpTrace

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n m t : Nat} {cfg : FilterConfig} {z : Socket}
    {s a b : Slot.CPU}

theorem cursorOrdinary (p : Horizon r k t) (view : ViewAt r k t) (forms : ExecutesForms r t) :
    Ordinary (HighLines.cursorOnly r k t cfg) := by
  refine ⟨fun _ => trivial,trivial,fun _ _ => trivial,?_⟩
  intro a b n z visit path same _
  change HighLines.Visit r k n t cfg z a at visit
  cases path with
  | nil => exact .inr ⟨n,Nat.le_refl _,fun _ => rfl,visit,trivial⟩
  | cons step tail =>
    obtain ⟨⟨peer,session⟩,eligible⟩ := visit
    have sim : Simulates r k t :=
      fun {_ _} edge => p.simulates view forms edge
    rcases session.link.stepQuiet p sim step with cut | ⟨j,lt,next,quiet⟩
    · exact .inl cut
    rcases next.walkQuiet p sim tail with cut | ⟨m,le,link,rest⟩
    · exact .inl cut
    have last : HighLines.Visit r k m t cfg z b :=
      ⟨⟨peer,session.preserve view link same⟩,
        eligible.preserve (by omega) same (.ofNoSend (quiet.join rest))⟩
    exact .inr ⟨m,by omega,fun bad => False.elim (by omega),last,trivial⟩

def PhysicalReads : Prop :=
  ∀ {r : KernelRun} {ed : JobChannel.Controller.Edition} {k t : Nat} {cfg : FilterConfig},
    PinnedRun r ed → Horizon r k t → ViewAt r k t → TlsLibraryContractAt r t →
    Main.bootKey r k ≠ none → ExecutesForms r t → Dispatches r k t → SendReturns r t →
    HighLines.GetLineTrace (HighLines.cursorOnly r k t cfg) ∧
      HighLines.TakeTrace (HighLines.cursorOnly r k t cfg)

theorem responseWalk (parse : Parser) (reads : PhysicalReads) : ResponseWalk := by
  intro r ed k n t cfg z peer s pin p view tls key forms dispatch sends session eligible input
  obtain ⟨line,byte⟩ := reads (cfg := cfg) pin p view tls key forms dispatch sends
  have first : HighLines.Visit r k n t cfg z s := ⟨⟨peer,session⟩,eligible.eligible⟩
  rcases responseTrace parse (cursorOrdinary (cfg := cfg) p view forms) line byte
      (n := n) (z := z) first eligible input with cut | ⟨m,y,u,bs,lt,last,prior,_,res,_⟩
  · exact .inl cut
  change HighLines.Visit r k m t cfg y u at last
  obtain ⟨⟨q,fin⟩,ok⟩ := last
  exact .inr ⟨m,y,q,u,_,lt,fin,ok,prior,res⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
