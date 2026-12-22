import Kernel.Proofs.ProcessOutScheduleLoop
import Kernel.Proofs.RunGuardPhysicalIdlePlan
import Kernel.Proofs.RunGuardPhysicalScanLocal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold ProcessFiles
open SlotModel.Schedule (IdlePoll)
open ProcessSwitch (Approach approachAnswer approachParked approachFresh approachExited)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

namespace ScheduleProof
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {k j t n : Nat} {ret : Addr} {i : Fin 16}
  {R : Relation} {T : Target}

theorem afterPoll (rules : RowRelation R) (h : Vacant w e sig b k x)
    (poll : IdlePoll ret (view x)) (le : k ≤ t) : R (traceWith e sig b) k t := by
  suffices ∀ fuel : Nat, t < k + fuel → R (traceWith e sig b) k t from
    this (t+1) (by omega)
  intro fuel
  induction fuel generalizing k x with
  | zero => omega
  | succ fuel ih =>
    intro bound
    rcases rules.progress (ScanLog.trapPoll h poll) h.actual h.covered le
        (fun hit => rules.scan (u := none) h.boot.1 (.inl hit)) with
      done | ⟨l,y,lo,hi,head,_,vac,next⟩
    · exact done
    exact rules.trans (by omega) (Nat.le_of_lt hi) head (ih vac next (Nat.le_of_lt hi) (by omega))

theorem approach (rules : RowRelation R) (calls : Retries R T) (choice : ChoiceCutOf R T)
    (start : Approach w e sig b k x) (cov : CoveredPrefix e sig b t)
    (le : k ≤ t) (away : Away e sig b k t) (target : T (traceWith e sig b) t) :
    R (traceWith e sig b) k t := by
  obtain ⟨u,ret,h,scan | ⟨v,run,pick⟩⟩ := start
  · exact throughScan rules calls choice h.boot.1 scan h.actual cov le away target
  rcases restartSteps (choice h run pick cov le away target) with
    done | ⟨l,y,u',ret',kl,lt,head,act,scan⟩
  · exact done
  exact rules.trans (Nat.le_of_lt kl) (Nat.le_of_lt lt) head
    (throughScan rules calls choice h.boot.1 scan act cov (Nat.le_of_lt lt)
      (fun r hr => away r (Nat.le_trans (Nat.le_of_lt kl) hr)) target)

theorem fault (rules : RowRelation R) (calls : Retries R T) (choice : ChoiceCutOf R T)
    (scan : WaitingScan w e sig b k x none 0x20749b)
    (out : FaultDecision w e sig b j (traceWith e sig b j) (traceWith e sig b (j+1)) i n k x)
    (cov : CoveredPrefix e sig b t) (le : k ≤ t) (away : Away e sig b k t)
    (target : T (traceWith e sig b) t) : R (traceWith e sig b) k t := by
  have facts := scan.parkFacts (fun _ no => nomatch no)
  rcases out.choice with ⟨ret,last⟩ | ⟨v,first,path⟩
  · have vac := out.vacant scan.boot last
    rcases rules.progress (vac.enterTrace ret) vac.actual vac.covered le
        (fun hit => rules.scan (u := none) scan.boot.1 (.inl hit)) with
      done | ⟨l,y,lo,hi,head,_,next,poll⟩
    · exact done
    exact rules.trans (by omega) (Nat.le_of_lt hi) head (afterPoll rules next poll (Nat.le_of_lt hi))
  refine approach rules calls choice (x := x) (w := w) ⟨none,0x20749b,facts,?_⟩ cov le away target
  rcases path with ⟨wait,atRetry,sp,stack⟩ | ⟨run,pick⟩
  · have hit := out.waitingRetry first wait atRetry sp stack
    refine .inl ⟨_,by omega,(facts.retryTrace hit rfl).weaken ?_⟩
    rintro _ _ ⟨fr,_,entry,prior⟩
    exact ⟨.inr (.inl ⟨_,_,_,_,entry,prior⟩),fr⟩
  exact .inr ⟨v,run,.inl pick⟩

theorem scheduleOf : ScheduleLaw R T := by
  intro rules read write readv writev wait poll choice
  intro w e sig b j i l x t _ start _ cov _ le away target
  have calls : Retries R T := @retries _ R T read write readv writev wait poll
  cases start with
  | answer h =>
    obtain ⟨_,ready⟩ := h
    exact approach rules calls choice (approachAnswer ready) cov le away target
  | park h => exact approach rules calls choice (approachParked h) cov le away target
  | fresh h => exact approach rules calls choice (approachFresh h) cov le away target
  | exit h entry => exact approach rules calls choice (approachExited h entry) cov le away target
  | fault h out => exact ScheduleProof.fault rules calls choice h out cov le away target

theorem betweenRelation : RowRelation Between := by
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ _ => ⟨fun _ _ _ _ _ => rfl,id⟩
  · intro s i j k _ _ f g
    exact Update.trans f g
  · intro w e sig b u k hw hit
    exact scanUpdate hw hit
  intro w e sig b v k hw hit
  exact advanceUpdate (v := v) (e := e) (sig := sig) (k := k)
    (o := obsWith e sig b k) hw (.inr hit)

theorem retryOf {nr : Addr} (h : RetryCut nr) : RetryCutOf Between T nr := by
  intro w e sig b u ret idle first n flag k x j a t p num cov le _
  exact h p num cov le

theorem choiceOf (h : ChoiceCut) : ChoiceCutOf Between T := by
  intro w e sig b u ret k x i t p run pick cov le away _
  exact h p run pick cov le away

end ScheduleProof

open ScheduleProof

theorem scheduleRows (read : RetryCut 0) (write : RetryCut 1)
    (readv : RetryCut 2) (writev : RetryCut 3) (wait : RetryCut 24) (poll : RetryCut 30)
    (choice : ChoiceCut) : ScheduleRows := by
  intro w e sig b j i l x t entry start actual cov lo le away
  let allCuts : Target := fun _ _ => True
  exact scheduleOf (T := allCuts) betweenRelation
    (@retryOf _ allCuts 0 read) (@retryOf _ allCuts 1 write)
    (@retryOf _ allCuts 2 readv) (@retryOf _ allCuts 3 writev)
    (@retryOf _ allCuts 24 wait) (@retryOf _ allCuts 30 poll) (@choiceOf _ allCuts choice)
    entry start actual cov lo le away trivial

end Kernel.Proofs.Direct.ProcessOutside
