import Harness.Proofs.ProcessTransportHighSysStageSpec
import Harness.Proofs.ProcessTransportHighSysReturn
import Harness.Proofs.ProcessTransportHighSysIssues
import Harness.Proofs.ProcessServiceCallsBoundary
import Harness.Proofs.ProcessScrubIssue
import Harness.Proofs.LibFieldsDest
import Harness.Proofs.ServiceHistoryMemory

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighSys
open Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Proofs.ProcessScrub (Regular Wiping)
open _root_.Harness.Proofs.ServiceObservable (serviceUser_iff)
open ServiceTrace (During Retry)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {k i j l t : Nat} {p : Code.Port} {s : Slot.CPU}

private theorem unwiped (steps : During (Regular r k t) i l) :
    ∀ a, ¬ Wiping r a i → ¬ Wiping r a l := by
  rintro a clear ⟨u,lo,hi,hit,reg⟩
  rcases Nat.lt_or_ge u i with lt|le
  · exact clear ⟨u,lo,lt,hit,reg⟩
  · exact (steps u le hi).2 hit reg

private theorem heapIssue {before : Slot.CPU} (req : Request p s)
    (args : Code.Port.Args p before s) (safe : p.Safe before)
    (lt : p.used before < (p.limit before).toNat)
    (low : p.fd = 0 → 0x100160390 ≤ (p.base before).toNat)
    (here : Boundary r j s) : LibFields.HeapIssue r j := by
  apply LibFields.HeapIssue.outside here
  have num : Kernel.Spec.Machine.gpr s 0 = p.fd := req.number
  have addr : Kernel.Spec.Machine.gpr s 6 =
      JobChannel.CoreTransfer.bump (p.base before) (p.used before) := args.address
  have high (read : p.fd = 0) : 0x100160390 ≤ (Kernel.Spec.Machine.gpr s 6).toNat := by
    have span := safe.1
    rw [addr,ServiceElf.History.Machine.addr (p.base before) (p.used before) (by omega)]
    exact Nat.le_trans (low read) (Nat.le_add_right _ _)
  refine ⟨?_,?_,?_⟩
  · intro read
    exact Or.inr (high (num.symm.trans read))
  · intro clock
    exact ((show p.fd ≠ 32 by cases p <;> decide) (num.symm.trans clock)).elim
  · rintro (random | recv)
    · exact ((show p.fd ≠ 33 by cases p <;> decide) (num.symm.trans random)).elim
    · exact ((show p.fd ≠ 35 by cases p <;> decide) (num.symm.trans recv)).elim

private theorem issued (req : Request p s) (dest : ServiceTrace.Destinations s)
    (heap : LibFields.HeapIssue r j)
    (here : Boundary r j s) (entry : Entered r j t s) : Regular r k t j := by
  refine _root_.Harness.Proofs.ProcessScrub.Step.ofIssue (req.issue dest here) entry.call ?_ heap
  rw [req.numberAt here]
  cases p <;> decide

private theorem interval (prior : During (Retry r s) i j) (now : Regular r k t j)
    (away : Away r.state 0 j l) : During (Regular r k t) i l := by
  intro u lo hi
  rcases Nat.lt_trichotomy u j with lt|rfl|lt
  · exact _root_.Harness.Proofs.ProcessScrub.Step.retry (prior u lo lt)
  · exact now
  · exact _root_.Harness.Proofs.ProcessScrub.Step.gap
      (fun user => (away u lt hi user).elim)
      (fun call => away u lt hi ⟨call.1,call.2.1⟩)
      (fun user _ _ => (away u lt hi user).elim)

theorem pipeStage (dispatch : ServiceTrace.Dispatch) : PipeStage := by
  intro r k t i p before s run visit req dest args safe lt low cleared launch
  obtain ⟨a,ka,ai,arrived,live⟩ := launch
  rcases dispatch run.horizon run.view run.dispatch (codeAt req.site p.pin)
      visit.lo visit.hi visit.here with
    ⟨prior,last⟩ | ⟨j,ij,_,prior,jt,here,entry,rest⟩
  · have steps : During (Regular r k t) i t :=
      fun u lo hi => _root_.Harness.Proofs.ProcessScrub.Step.retry (prior u lo hi)
    refine .inl ⟨fun u lo hi => (steps u lo hi).1,?_⟩
    intro call
    have hi := visit.hi
    have boundary := last (serviceUser_iff.mp call.1)
    exact ⟨a,ka,by omega,arrived,s,boundary.projection,visit.scratch,
      .inl ⟨p,before,req.site.ip,args,safe,lt,cleared,fun h => unwiped steps a (live h)⟩⟩
  have now := issued (k := k) req dest (heapIssue req args safe lt low here) here entry
  rcases rest with gap | ⟨l,top,ret,_⟩
  · have steps := interval (l := t) prior now (fun u lo hi => gap u lo (by omega))
    exact .inl ⟨fun u lo hi => (steps u lo hi).1,fun call =>
      (gap t jt (Nat.lt_succ_self t) (serviceUser_iff.mp call.1)).elim⟩
  have retry : Retries r i j s :=
    ⟨ij,here,fun u lo hi user => ⟨(prior u lo hi user).1,(prior u lo hi user).2.1⟩⟩
  obtain ⟨b,bs,back⟩ := req.returned run.horizon run.first run.view
    visit.lo top visit.history retry entry ret
  have steps := interval prior now ret.next.away
  exact .inr ⟨l,Nat.le_of_lt back.later,top,fun u lo hi => (steps u lo hi).1,
    b,bs,back,unwiped steps⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighSys
