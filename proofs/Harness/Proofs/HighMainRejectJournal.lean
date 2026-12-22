import Harness.Proofs.HighMainRejectWalk
import Harness.Proofs.HighMainRejectJournalSpec
import Harness.Proofs.HighMainRejectErasePath
import Harness.Proofs.HighMainCallsSpec
import Harness.Proofs.HighMainWriteReceipt
import Harness.Proofs.AppWalkJournalExit

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
open JobChannel.Startup (pcAt)
open _root_.Harness.Spec.Headline
open _root_.Harness.Proofs.ServiceObservable (JournalQuiet)
open Write (Receipt)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {k n t : Nat} {s u root origin o : Slot.CPU} {ret : Nat}

private theorem silentPath (walk : JournalWalk) (writes : HighSys.Writes)
    (run : Run r k t) (bound : k+n ≤ t) (src : Boundary r (k+n) s)
    (path : CertWalk s u) (last : JournalTarget u.RIP) :
    (JournalQuiet r (k+n) t ∧ Pipes.sent r k (t-k) .reply = Pipes.sent r k n .reply) ∨
    ∃ m, k+m ≤ t ∧ Boundary r (k+m) u ∧ JournalQuiet r (k+n) (k+m) ∧
      Pipes.sent r k m .reply = Pipes.sent r k n .reply := by
  rcases walk run bound src path last with
    ⟨quiet,calls⟩ | ⟨m,le,hi,dest,quiet,calls,_,_⟩
  · exact .inl ⟨quiet,(Receipt.cut writes run src bound quiet calls).unchanged⟩
  exact .inr ⟨m,hi,dest,quiet,(Receipt.path writes run src le hi quiet calls).unchanged⟩

theorem journalCleanup (walk : JournalWalk) (writes : HighSys.Writes)
    (leave : Leave) (exit : AppWalk.JournalExit) : JournalCleanup := by
  intro r k n t root s rc run bound src clean
  obtain ⟨u,path,stop⟩ := leave clean
  rcases silentPath walk writes run bound src path (by rw [stop.site.ip]; decide) with
    done | ⟨m,hi,dest,quiet,same⟩
  · exact done
  obtain ⟨rest,sent⟩ := exit run.horizon run.view run.dispatch hi dest stop.site stop.nr
  exact ⟨joinJournal quiet rest,sent.trans same⟩

private theorem journalBack (walk : JournalWalk) (writes : HighSys.Writes)
    (back : FailureBack) (cleanup : JournalCleanup) (run : Run r k t)
    (bound : k+n ≤ t) (src : Boundary r (k+n) s)
    (caller : Code.Failure.Caller root origin o s ret) (site : Http.Cpu.At s 0x4c68) :
    JournalQuiet r (k+n) t ∧ Pipes.sent r k (t-k) .reply = Pipes.sent r k n .reply := by
  obtain ⟨u,path,clean⟩ := back caller site
  rcases silentPath walk writes run bound src path (by rw [clean.here.ip]; decide) with
    done | ⟨m,hi,dest,quiet,same⟩
  · exact done
  obtain ⟨rest,sent⟩ := cleanup run hi dest clean
  exact ⟨joinJournal quiet rest,sent.trans same⟩

private theorem journalSend (walk : JournalWalk) (writes : HighSys.Writes)
    (write : FailureWriteJournal) (back : FailureBack) (cleanup : JournalCleanup)
    (run : Run r k t) (bound : k+n ≤ t) (src : Boundary r (k+n) s)
    (path : CertWalk s u) (send : Code.Failure.Sending root origin o u ret)
    (zero : Code.Port.failure.used u = 0) :
    JournalQuiet r (k+n) t ∧ WritePrefix r k n (t-k) Code.Failure.bytes := by
  rcases silentPath walk writes run bound src path (by rw [send.here.ip]; decide) with
    ⟨quiet,same⟩ | ⟨m,hi,dest,quiet,same⟩
  · exact ⟨quiet,[],by rw [same,List.append_nil],List.nil_prefix⟩
  rcases write run hi dest send zero with
    ⟨rest,out,eq,part⟩ | ⟨l,v,_,lt,last,caller,site,during,out,eq,part⟩
  · exact ⟨joinJournal quiet rest,out,by rw [eq,same],part⟩
  obtain ⟨rest,sent⟩ := journalBack walk writes back cleanup run lt last caller site
  exact ⟨joinJournal quiet (joinJournal during rest),out,by rw [sent,eq,same],part⟩

theorem journalInvalid (walk : JournalWalk) (writes : HighSys.Writes)
    (start : InvalidStart) (write : FailureWriteJournal) (back : FailureBack)
    (cleanup : JournalCleanup) : JournalInvalid := by
  intro r k n t root s book run bound src ctx site
  obtain ⟨_,_,path,send,zero⟩ := start ctx site
  exact journalSend walk writes write back cleanup run bound src path send zero

theorem journalRejected (step : JournalStep) (walk : JournalWalk) (writes : HighSys.Writes)
    (reject : RejectStep) (start : ProtectedFailureStart) (write : FailureWriteJournal)
    (back : FailureBack) (cleanup : JournalCleanup) : JournalRejected := by
  rintro r k n t root s run bound src ⟨_,ctx,site,status⟩
  obtain ⟨o,edge,call,keep⟩ := reject (n := 5) (ctx.base.saved site (by decide))
  rcases step run bound src edge (by rw [call.frame.rip]; decide) with
    ⟨quiet,calls⟩ | ⟨m,nm,hi,dest,quiet,calls,arrived,before⟩
  · exact ⟨quiet,.inl (Receipt.cut writes run src bound quiet calls).unchanged⟩
  have same := (Receipt.path writes run src (Nat.le_of_lt nm) hi quiet calls).unchanged
  have seen : FailureArrival r k n t := by
    refine ⟨k+m-1,by omega,by omega,before.trans site.ip,
      arrived ServiceSite.unavailable call.frame.rip,?_⟩
    rw [show k+m-1+1-k = m by omega]
    exact same
  obtain ⟨u,wipe,send,zero⟩ := start ctx call keep (.inl ⟨rfl,status⟩)
  obtain ⟨rest,out,eq,part⟩ :=
    journalSend walk writes write back cleanup run hi dest wipe.cert send zero
  exact ⟨joinJournal quiet rest,.inr ⟨seen,out,by rw [eq,same],part⟩⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
