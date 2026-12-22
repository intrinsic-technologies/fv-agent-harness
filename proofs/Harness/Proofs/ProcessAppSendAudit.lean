import Harness.Proofs.ProcessAppSendInvoke
import Harness.Proofs.ProcessAppSendPayments
import Harness.Proofs.ProcessAppSendQuiet
import Harness.Proofs.ProcessTransportCursorJournalWalk
import Harness.Proofs.Guarantees.ReplyHistoryJournalClock

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open _root_.Harness.Proofs.ServiceObservable (arrival_iff serviceUser_iff)
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Secure
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

structure Audit (r : KernelRun) (k t : Nat) : Prop extends Context r k t where
  clock : AppRead.JournalClock
  walk : JournalWalk
  calls : JournalOnlineCalls

variable {r : KernelRun} {k n i t j l start : Nat} {s a b u q : Slot.CPU}
    {vs : List Word} {xs input : Bytes} {earlier : List TlsExchange} {x : TlsExchange}
    {cfg : FilterConfig} {z : Socket} {peer : Peer}

theorem restart (h : JournalSession i r k n t cfg z peer s) :
    JournalSession (k+n) r k n t cfg z peer s :=
  ⟨⟨h.link.toBoundary,h.link.reach,h.link.bound,fun _ lo hi => by omega,.empty⟩,h.online,h.network⟩

theorem Audit.keep (w : Audit r k t) (h : JournalSession i r k n t cfg z peer s)
    (link : JournalLinked j r k l t cfg z u) (same : SameTransport s u) :
    JournalSession j r k l t cfg z peer u :=
  ⟨link,h.online,h.network.preserve link.reach same (.backed (link.backed w.view))⟩

theorem Audit.travel (w : Audit r k t) (h : JournalSession i r k n t cfg z peer s)
    (path : CleanWalk s u) (same : SameTransport s u) :
    JournalCut r i t ∨ ∃ m, n ≤ m ∧ JournalSession i r k m t cfg z peer u ∧ (n = m → s = u) := by
  rcases w.walk h.link w.horizon w.view w.forms path with done | ⟨m,le,link,stuck⟩
  · exact .inl done
  exact .inr ⟨m,le,w.keep h link same,stuck⟩

theorem Audit.path (w : Audit r k t) (h : JournalSession i r k n t cfg z peer s)
    (p : Path s u j) :
    JournalCut r i t ∨ ∃ m, n ≤ m ∧ JournalSession i r k m t cfg z peer u := by
  rcases w.travel h p.clean (sameMemory p.mem) with done | ⟨m,le,link,_⟩
  · exact .inl done
  exact .inr ⟨m,le,link⟩

theorem Audit.sample (w : Audit r k t) (h : JournalSession i r k n t cfg z peer s)
    (point : Secure.Point s 0x1728 6 vs) :
    JournalCut r i t ∨ ∃ m a b u value, n < m ∧ JournalSession i r k m t cfg z peer u ∧
      Secure.Point u 0x172d 6 vs ∧ Stable (environment r k t) s u ∧
      Mixed (environment r k t) s u [.syscall a b] ∧
      Clock.Response a b value ∧ gpr u 0 = value.ns := by
  obtain ⟨v,call,step⟩ := clockStep point
  rcases w.clock (d := 0) h.link w.horizon w.view w.forms point.toFrame call step
      (by decide) (by decide) (by decide) with done | ⟨m,a,b,u,value,lt,link,_,path,edge,resp,back⟩
  · exact .inl done
  obtain ⟨after,same,stable,mix⟩ := clockBack (r := r) (k := k) (t := t) point path edge back
  exact .inr ⟨m,a,b,u,value,lt,w.keep h link same,after,stable,mix,resp,back.answer⟩

theorem Audit.invoke (w : Audit r k t) (h : JournalSession (k+n) r k l t cfg z peer s)
    (prior : Progress r k n start earlier x input xs) (le : n ≤ l)
    (prep : Prepared s q u vs xs a b) :
    Stopped r k n t start earlier x input ∨
      ∃ m y p d, l < m ∧ JournalSession (k+m) r k m t cfg y p d ∧ y.prior = z.prior ∧
        Secure.Point d 0x1764 6 vs ∧ WroteChunk (environment r k t) s d xs a b ∧
        Recorded r k m start earlier x input false ∧
        (writeOK (dword d 0) xs → Progress r k m start earlier x input (xs.drop (dword d 0).toNat)) ∧
        PostCalls r (k+n) (k+m) := by
  have bound : k+n ≤ t := by have := h.link.bound; omega
  rcases w.path h prep.path with done | ⟨j,ord,before⟩
  · exact .inl (prior.stop bound done)
  rcases before.link.retryProtected w.horizon (P := fun o => Boundary r (o+1) u)
      (fun o lo => w.horizon.advance w.view w.forms prep.step (by omega)) with
      done | ⟨o,later,lt,link,dest,_⟩
  · exact .inl (prior.stop bound done)
  have hit : serviceArrival r (k+o) SecureForeign.mbedtls_ssl_write.pc = true :=
    arrival_iff.mpr ⟨serviceUser_iff.mpr link.user,serviceUser_iff.mpr dest.user,
      dest.agree.regs.rip.symm.trans prep.point.rip⟩
  have pend := (prior.move (m := o) (by omega) link.quiet).enter hit dest prep.attempt
  have calls := link.calls.ordinary dest.user
  have entry : JournalLinked (k+o+1) r k (o+1) t cfg z u :=
    ⟨dest,link.reach,lt,fun _ lo hi => by omega,.empty⟩
  have session := w.keep before entry prep.same
  obtain ⟨lib,outer⟩ := prep.pending w.toContext (j := k+o) (by omega) hit
    link.agree.regs.rip.symm dest
  obtain ⟨ed,pin⟩ := w.pinned
  rcases w.calls pin w.horizon w.view w.tls w.forms session prep.point.mapped lib outer with
      done | ⟨m,y,p,d,strict,next,same,back,event,inside⟩
  · exact .inl ((pend.record.stop lt done).prepend calls)
  have result := foreignReturn (k := k) (i := k+o) (j := k+m) (by omega) (by omega)
    next.link.bound dest next.link.toBoundary hit lib.args back
  obtain ⟨point,chunk⟩ := prep.returned result
  obtain ⟨record,paid⟩ := pend.returned strict event
    (dest.projection.top.trans prep.point.bank.top) next.link.toBoundary
  exact .inr ⟨m,y,p,d,by omega,next,same,point,chunk,record,paid,calls.append inside⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend
