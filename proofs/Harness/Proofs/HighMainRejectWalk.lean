import Harness.Proofs.HighMainRejectWalkSpec
import Harness.Proofs.ProcessServiceCallsTrace
import Harness.Proofs.ProcessTransportCursorJournalWalk

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
open JobChannel.Startup (pcAt)
open _root_.Harness.Spec.Headline
open _root_.Harness.Proofs.ServiceObservable (JournalQuiet arrival_iff serviceUser_iff)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {i j l : Nat} {s : Slot.CPU}

theorem joinJournal (first : JournalQuiet r i j) (second : JournalQuiet r j l) :
    JournalQuiet r i l := by
  intro m lo hi
  rcases Nat.lt_or_ge m j with early | late
  · exact first m lo early
  · exact second m late hi

private theorem retryCut (retry : ServiceTrace.During (ServiceTrace.Retry r s) i j) :
    JournalCut r i j := by
  constructor
  · intro m lo hi
    have absent (off : Nat) : serviceArrival r m off = false := by
      apply Bool.eq_false_iff.mpr
      intro hit
      obtain ⟨a,b,_⟩ := arrival_iff.mp hit
      exact (retry m lo hi (serviceUser_iff.mp a)).2.2.1 (serviceUser_iff.mp b)
    exact ⟨absent _,absent _,absent _,absent _⟩
  · intro m lo hi call
    exact ((retry m lo hi ⟨call.1,call.2.1⟩).2.1 call).elim

theorem journalStep (advance : ServiceTrace.Advance) : JournalStep := by
  intro r k n t s u run bound here edge last
  rcases advance run.horizon run.view run.forms edge.service (Nat.le_add_right k n) bound here with
    retry | ⟨j,lo,_,retry,jt,before,after⟩
  · exact .inl (retryCut retry)
  have cut := JournalCut.advance (retryCut retry) after last
  refine .inr ⟨j+1-k,by omega,by omega,?_⟩
  rw [show k+(j+1-k) = j+1 by omega,show j+1-1 = j by omega]
  exact ⟨after,cut.1,cut.2,fun _ ip => arrival_iff.mpr
    ⟨serviceUser_iff.mpr before.user,serviceUser_iff.mpr after.user,after.rip.trans ip⟩,before.rip⟩

theorem journalWalk (step : JournalStep) : JournalWalk := by
  intro r k n t s u run bound here path last
  induction path generalizing n with
  | nil =>
    exact .inr ⟨n,Nat.le_refl _,bound,here,fun _ lo hi => by omega,PostCalls.empty,
      fun _ => rfl,fun bad => (Nat.lt_irrefl _ bad).elim⟩
  | @cons s a u edge tail ih =>
    rcases step run bound here edge (tail.source last) with
      stop | ⟨m,nm,mt,next,quiet,calls,arrive,_⟩
    · exact .inl stop
    rcases ih mt next last with
      ⟨q,c⟩ | ⟨l,ml,lt,dest,q,c,same,hit⟩
    · exact .inl ⟨joinJournal quiet q,calls.append c⟩
    refine .inr ⟨l,by omega,lt,dest,joinJournal quiet q,calls.append c,fun eq => False.elim (by omega),?_⟩
    intro _ off ip
    rcases Nat.eq_or_lt_of_le ml with eq | strict
    · subst l
      exact arrive off ((congrArg (fun x : Slot.CPU => x.RIP) (same rfl)).trans ip)
    · exact hit strict off ip

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
