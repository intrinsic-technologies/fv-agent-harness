import Harness.Proofs.Guarantees.HttpRouteResponse
import Harness.Proofs.ProcessTransportCursorJournalWalk
import Harness.Proofs.ProcessTransportAppEntryJournal
import Harness.Proofs.ProcessTransportAppFinishJournal
import Harness.Proofs.ServiceHighPostCleanup
import Harness.Proofs.ServiceHighPostHeader
import Harness.Proofs.ServiceHighPostMoves
import Harness.Proofs.HighMainRejectEraseSpec
import Harness.Proofs.AppWalkJournalStartSpec

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000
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
open Http.Cpu
open Secure (globalEnd startedAddr connectedAddr verifiedAddr)

structure Request (r : KernelRun) (k n m : Nat) (key wire : Bytes)
    (earlier : List TlsExchange) (root : Slot.CPU) : Prop where
  run : HighMain.Run r k (k+n)
  keyed : Main.bootKey r k = some key
  fresh : tlsAttempts r k m = earlier ++ [{tick := k+m, body := wire}]
  ready : PostReady root (pcAt 0x4aed) key wire
  high : globalEnd + 2304 ≤ (stackPtr root).toNat

structure Routines (r : KernelRun) (k n : Nat) : Prop where
  turn : AppEntry.TurnJournal
  buffer : BufferGuest
  send : AppSend.JournalRun
  response : HighHttp.ResponseTrace (parserJournal r k (k+n) (AppWalk.config r k))
  erase : HighMain.PostErases
  finish : AppFinish.JournalWalk

structure Online (r : KernelRun) (k n m i : Nat) (z : Socket) (peer : Peer) (s : Slot.CPU) : Prop where
  session : JournalSession (k+i) r k i (k+n) (AppWalk.config r k) z peer s
  setup : tlsSetupBefore r (k+i+1) (k+m) (setupOrder ++ confirmation)
  verified : memLoad s.external verifiedAddr 8 = 1
  started : memLoad s.external startedAddr 8 = 1
  connected : memLoad s.external connectedAddr 8 = 1

structure Finishable (r : KernelRun) (k n i : Nat) (z : Socket) (s : Slot.CPU)
    (raw : Bytes) : Prop where
  arena : ArenaReady s
  verified : memLoad s.external verifiedAddr 8 = 1 → memLoad s.external connectedAddr 8 = 1
  live : memLoad s.external connectedAddr 8 = 1 →
    ∃ peer, JournalSession (k+i) r k i (k+n) (AppWalk.config r k) z peer s
  again : raw ≠ [] → memLoad s.external startedAddr 8 = 1 ∧ memLoad s.external connectedAddr 8 = 1

variable {r : KernelRun} {k n m i j : Nat} {key wire raw : Bytes}
    {earlier : List TlsExchange} {ws hs bs : List TlsWrite}
    {root s u v : Slot.CPU} {z y : Socket} {peer other : Peer}

theorem preserveSession {start stop : Nat}
    (before : JournalSession start r k i (k+n) (AppWalk.config r k) z peer s)
    (run : HighMain.Run r k (k+n))
    (link : JournalLinked stop r k j (k+n) (AppWalk.config r k) z u)
    (same : SameTransport s u) :
    JournalSession stop r k j (k+n) (AppWalk.config r k) z peer u :=
  ⟨link,before.online,before.network.preserve link.reach same (.backed (link.backed run.view))⟩

theorem Online.finishable (h : Online r k n m i z peer s) : Finishable r k n i z s raw :=
  ⟨.inl h.started,fun _ => h.connected,fun _ => ⟨peer,h.session⟩,
    fun _ => ⟨h.started,h.connected⟩⟩

theorem Finishable.failedStart {start : Nat}
    (h : AppWalk.JournalStarted start r k i (k+n) z s u false) :
    Finishable r k n i z u [] := by
  rcases h.connection with ⟨_,offline,arena⟩ | ⟨up,started,peer,session⟩
  · have impossible : (0 : BitVec 8) ≠ 1 := by decide
    exact ⟨arena,fun one => (impossible (h.verified.symm.trans one)).elim,
      fun one => (impossible (offline.symm.trans one)).elim,fun ne => (ne rfl).elim⟩
  · exact ⟨.inl started,fun _ => up,fun _ => ⟨peer,restart session.link,session.online,
      session.network⟩,fun _ => ⟨started,up⟩⟩

theorem Online.move (h : Online r k n m i z peer s) (le : i ≤ j)
    (session : JournalSession (k+j) r k j (k+n) (AppWalk.config r k) y other u)
    (flags : Secure.SameFlags s u) : Online r k n m j y other u :=
  ⟨session,setupExtend h.setup (by omega),(flags.byte (.inl rfl)).trans h.verified,
    (flags.byte (.inr (.inr rfl))).trans h.started,(flags.byte (.inr (.inl rfl))).trans h.connected⟩

theorem Online.advance (h : Online r k n m i z peer s)
    (p : Request r k n m key wire earlier root)
    (out : Outgoing r k m i key wire earlier ws)
    (path : CertWalk s u) (dest : JournalTarget u.RIP)
    {lo hi : Nat} (change : Binary.Change s u lo hi) (above : globalEnd ≤ lo) :
    Outcome r k n m key wire earlier root ∨
      ∃ j, i ≤ j ∧ Online r k n m j z peer u ∧ Outgoing r k m j key wire earlier ws := by
  have link := h.session.link
  rcases link.walkQuiet p.run.horizon (p.run.horizon.simulates p.run.view p.run.forms) path dest with
    done | ⟨j,le,next,_⟩
  · exact .inl (out.current.cut out.lower (Nat.le_of_add_le_add_left link.bound) out.calls done)
  have same := SameTransport.above change (Nat.le_trans (by decide) above)
  have session := preserveSession h.session p.run (restart next) same
  exact .inr ⟨j,le,h.move le session (Secure.flags_stack change above),out.move le next⟩

end Harness.Proofs.ServiceObservable.HttpRoute
