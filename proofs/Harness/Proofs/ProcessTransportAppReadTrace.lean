import Harness.Proofs.ProcessTransportAppReadObserve

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ServiceObservable (JournalQuiet)
open _root_.Harness.Proofs.ServiceObservable.HttpRoute (ReadSpan)
open _root_.Harness.Proofs
open Secure
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

def Outcome (r : KernelRun) (k n t : Nat) (cfg : FilterConfig) (z : Socket) (root : Slot.CPU) : Prop :=
  (∃ ds, ReadSpan r (k+n) t ds ∧ PostCalls r (k+n) t) ∨
    ∃ m y q v bs ds, n < m ∧ JournalSession (k+m) r k m t cfg y q v ∧
      y.prior = z.prior ∧ Result root v bs ∧ ReadSpan r (k+n) (k+m) ds ∧
      ReplyHistory.Joined r (k+n) (k+m) [bs] ds ∧ PostCalls r (k+n) (k+m)

structure Log (r : KernelRun) (i j : Nat) (ds : List Bytes) : Prop where
  reads : ReadSpan r i j ds
  calls : PostCalls r i j

variable {r : KernelRun} {k n m t i j l a : Nat} {root s d e : Slot.CPU}
    {ds : List Bytes} {raw : Bytes} {cfg : FilterConfig} {z y : Socket} {peer : Peer}

theorem Log.more (h : Log r i j ds) (le : j ≤ l) (quiet : JournalQuiet r j l) :
    ReadSpan r i l ds := by
  have joined := h.reads.join (.quiet le quiet)
  rw [List.append_nil] at joined
  exact joined

theorem Log.cut (h : Log r (k+n) a ds) (le : a ≤ t) (done : JournalCut r a t) :
    Outcome r k n t cfg z root :=
  .inl ⟨ds,h.more le done.1,h.calls.append done.2⟩

theorem stopped (le : k+n ≤ t) (done : JournalCut r (k+n) t) : Outcome r k n t cfg z root :=
  .inl ⟨[],.quiet le done.1,done.2⟩

theorem Audit.failed (w : Audit r k t) (h : JournalSession a r k m t cfg y peer s)
    (lo : n ≤ m) (init : a ≤ k+m) (prior : y.prior = z.prior)
    (log : Log r (k+n) a []) (exit : Exit root s []) :
    Outcome r k n t cfg z root := by
  rcases w.finish h exit with done | ⟨u,v,lt,last,result,_,_⟩
  · exact log.cut (Nat.le_trans init h.link.bound) done
  exact .inr ⟨u,y,peer,v,[],[],by omega,restart last,prior,result,
    log.more (by omega) last.link.quiet,.failed (by omega),log.calls.append last.link.calls⟩

theorem Audit.positive (w : Audit r k t) (h : JournalSession (a+1) r k m t cfg y peer e)
    (lo : k+n ≤ a) (init : a+1 ≤ k+m) (prior : y.prior = z.prior)
    (log : Log r (k+n) (a+1) [raw]) (read : serviceArrival r a ServiceSite.readResume = true)
    (entry : Boundary r (a+1) d) (good : Positive root d e raw) :
    Outcome r k n t cfg z root := by
  have bound := Nat.le_trans init h.link.bound
  obtain ⟨x,call,edge⟩ := secondClock good.point
  rcases w.timer h good.point call edge with done | ⟨b,f,lt,after,pf,timer,hit⟩
  · exact log.cut bound done
  obtain ⟨u,path,⟨q,before,step⟩,exit,result⟩ := good.masked pf timer
  rcases AppSend.journalWalkOfStep w.step after.link w.horizon w.view w.forms before.clean
      with done | ⟨j,le,pre,_⟩
  · exact log.cut bound done
  rcases w.step pre w.horizon w.view w.forms step (by rw [path.ip]; decide)
      with done | ⟨p,more,link,arrive,ip⟩
  · exact log.cut bound done
  have live := w.keep after link (unchanged path.mem)
  rcases w.finish live exit with done | ⟨c,v,later,last,res,take,copy⟩
  · exact log.cut bound done
  have hb : k+b-1+1 = k+b := by omega
  have hp : k+p-1+1 = k+p := by omega
  have hc : k+c-1+1 = k+c := by omega
  have time : Boundary r (k+b-1+1) f := by rw [hb]; exact after.link.toBoundary
  have seen : ReplyHistory.CheckedRead r a (k+b-1) (k+p-1) (k+c-1) :=
    checked (a := a) (b := k+b-1) (mask := k+p-1) (c := k+c-1) (by omega) (by omega) (by omega) entry time
      (s := u) (v := v) (by rw [hp]; exact link.toBoundary)
      (by rw [hc]; exact last.link.toBoundary) read good.good hit (ip.trans before.ip)
      (arrive _ path.ip) result take copy (by rw [hc]; exact last.link.quiet)
  refine .inr ⟨c,y,peer,v,_,[raw],by omega,restart last,prior,res,
    log.more (by omega) last.link.quiet,?_,log.calls.append last.link.calls⟩
  rw [← sampledTime time]
  exact .checked lo seen hc good.length

theorem Audit.returned (w : Audit r k t) (h : JournalSession (k+m) r k m t cfg y peer d)
    (lt : n < m) (prior : y.prior = z.prior) (req : Request root s 0x17c7)
    (back : Resumed s d (bank root)) (quiet : JournalQuiet r (k+n) (k+m-1))
    (read : serviceArrival r (k+m-1) ServiceSite.readResume = true)
    (calls : PostCalls r (k+n) (k+m)) :
    Outcome r k n t cfg z root := by
  have eq : k+m-1+1 = k+m := by omega
  have boundary : Boundary r (k+m-1+1) d := by rw [eq]; exact h.link.toBoundary
  have pre : ReadSpan r (k+n) (k+m-1) [] := .quiet (by omega) quiet
  rcases req.count back with ⟨u,path,exit,neg⟩ | ⟨e,raw,path,good⟩
  · have reads := pre.join (failedRead boundary read neg)
    rw [eq] at reads
    have log : Log r (k+n) (k+m) [] := ⟨reads,calls⟩
    rcases w.walk h path.clean (unchanged path.mem) with done | ⟨l,le,live⟩
    · exact log.cut h.link.bound done
    exact w.failed live (by omega) (by omega) prior log exit
  have block := good.block
  rw [path.mem] at block
  have reads := pre.join (received boundary read good.good block good.size)
  have log : Log r (k+n) (k+m-1+1) [raw] :=
    ⟨reads,by rw [eq]; exact calls⟩
  have active : JournalSession (k+m-1+1) r k m t cfg y peer d := by rw [eq]; exact h
  rcases w.walk active path.clean (unchanged path.mem) with done | ⟨l,le,live⟩
  · exact log.cut (by rw [eq]; exact h.link.bound) done
  exact w.positive live (by omega) (by omega) prior log read boundary good

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead
