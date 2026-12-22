import Harness.Proofs.Guarantees.HttpRouteOutcome
import Harness.Proofs.Guarantees.AuthorizeSetup
import Harness.Proofs.ProcessAppSendJournal
import Harness.Proofs.HighMainSpec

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

structure Outgoing (r : KernelRun) (k m i : Nat) (key wire : Bytes)
    (earlier : List TlsExchange) (ws : List TlsWrite) : Prop where
  lower : m ≤ i
  calls : PostCalls r (k+m) (k+i)
  record : tlsAttempts r k i = earlier ++ [{tick := k+m, body := wire, writes := ws}]
  order : SendOrder r key {tick := k+m, body := wire, writes := ws}

variable {r : KernelRun} {k n m i j ra : Nat} {key wire xs : Bytes}
    {earlier : List TlsExchange} {ws hs bs : List TlsWrite}
    {root s u : Slot.CPU} {z : Socket} {peer : Peer}

theorem Outgoing.first (record : tlsAttempts r k m = earlier ++ [{tick := k+m, body := wire}]) :
    Outgoing r k m m key wire earlier [] :=
  ⟨Nat.le_refl _,.empty,record,.header (.between .nil) rfl⟩

theorem Outgoing.move (h : Outgoing r k m i key wire earlier ws)
    (le : i ≤ j) (link : JournalLinked (k+i) r k j (k+n) (AppWalk.config r k) z u) :
    Outgoing r k m j key wire earlier ws :=
  ⟨Nat.le_trans h.lower le,h.calls.append link.calls,(link.quiet.same le).trans h.record,h.order⟩

theorem Outgoing.current (h : Outgoing r k m i key wire earlier ws) :
    Current r k i (k+m) key wire earlier :=
  ⟨_,h.record,rfl,rfl,h.order⟩

theorem Outgoing.early (h : Outgoing r k m i key wire earlier ws) :
    BeforeCleanup r k m i key wire earlier {tick := k+m, body := wire, writes := ws} [] :=
  .early h.lower h.record rfl rfl h.order rfl

theorem headerOrder (cut : SendCut r (k+m) (Http.header key wire.length) hs) :
    SendOrder r key {tick := k+m, body := wire, writes := hs.reverse ++ []} := by
  refine .header ?_ rfl
  simpa only [List.append_nil,List.reverse_reverse] using cut

theorem bodyOrder (first : PaidWrites r (k+m) (Http.header key wire.length) hs [])
    (cut : SendCut r (k+m) wire bs) :
    SendOrder r key {tick := k+m, body := wire, writes := bs.reverse ++ hs.reverse} := by
  refine .body ?_ first cut rfl
  simp only [List.reverse_append,List.reverse_reverse]

theorem sendPhase (send : AppSend.JournalRun) (run : HighMain.Run r k (k+n))
    (keyed : Main.bootKey r k = some key)
    (h : Outgoing r k m i key wire earlier ws)
    (session : JournalSession (k+i) r k i (k+n) (AppWalk.config r k) z peer s)
    (site : ra ∈ [0x1bbb,0x1bca]) (point : Secure.Point s 0x16fd 13 [pcAt ra])
    (source : ByteSource s (gpr s 7) xs) (size : (gpr s 6).toNat = xs.length)
    (fit : (gpr s 7).toNat + xs.length ≤ 2^64)
    (location : (stackPtr s).toNat ≤ (gpr s 7).toNat ∨
      (0x10016067c ≤ (gpr s 7).toNat ∧ (gpr s 7).toNat + xs.length ≤ 0x1013e7db0))
    (setup : tlsSetupBefore r (k+i+1) (k+m) (setupOrder ++ confirmation))
    (verified : memLoad s.external Secure.verifiedAddr 8 = 1)
    (order : ∀ ds, SendCut r (k+m) xs ds →
      SendOrder r key {tick := k+m, body := wire, writes := ds.reverse ++ ws}) :
    Outcome r k n m key wire earlier root ∨
      ∃ j y q u ok, ∃ ds : List TlsWrite,
        i < j ∧ JournalSession (k+j) r k j (k+n) (AppWalk.config r k) y q u ∧
        Secure.Sent (AppSend.environment r k (k+n)) s u xs ok ∧
        Outgoing r k m j key wire earlier (ds.reverse ++ ws) ∧
        (ok = true → PaidWrites r (k+m) xs ds []) := by
  obtain ⟨ed,pin⟩ := run.pin
  have present : Main.bootKey r k ≠ none := by rw [keyed]; simp
  rcases send pin run.horizon run.view run.tls run.forms present session site point
      source size fit location setup verified h.record rfl with
    ⟨recorded,calls⟩ | ⟨j,y,q,u,ok,lt,next,_,sent,⟨ds,record,cut,done⟩,calls⟩
  · rw [Nat.add_sub_cancel_left] at recorded
    obtain ⟨ds,record,cut,_⟩ := recorded
    have le := Nat.le_trans h.lower (Nat.le_of_add_le_add_left session.link.bound)
    have last : Outgoing r k m n key wire earlier (ds.reverse ++ ws) :=
      ⟨le,h.calls.append calls,record,order ds cut⟩
    exact .inl (last.current.stop le (.ofLive last.calls))
  · exact .inr ⟨j,y,q,u,ok,ds,lt,next,sent,
      ⟨Nat.le_trans h.lower (Nat.le_of_lt lt),h.calls.append calls,record,order ds cut⟩,done⟩

end Harness.Proofs.ServiceObservable.HttpRoute
