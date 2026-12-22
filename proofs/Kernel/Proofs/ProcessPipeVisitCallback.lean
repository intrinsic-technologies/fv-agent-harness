import Kernel.Proofs.ProcessPipeVisitPrior
import Kernel.Proofs.BlockedOrigin
import Kernel.Proofs.PipeRetryTransfers
import Kernel.Proofs.ProcessPipeUnselectedParkBound
import Kernel.Proofs.ProcessPipeVectorHistory

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVisit
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Spec.Execution ProcessPipeCall RunGuardCold PipeRetry
open SlotModel.Schedule (roundSlot retrySp)
open SlotModel.SysTransition (procWord)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a : PlatformState} {k d l t L : Nat} {p : Rings.Pipe} {wr dir : Bool}
  {xs : List UInt8} {u : Option Slot} {ret : Addr} {idle flag : Bool} {first n : Nat}

private theorem reachedScalar (body : SleepingTransfer) (other : StrongUnselectedRetry)
    (h : ParkHandler w e sig b u ret idle first n flag d x l a)
    (old : Sleepers w e sig b d x) (prev : ParkPrefix first n x.cpu.external)
    (cut : ParkDispatchCut w e sig (roundSlot first n) (retrySp idle) d x l a)
    (inside : Inside e sig b l t) (start : FirstUser (traceWith e sig b) k)
    (cov : CoveredPrefix e sig b L) (lt : t < L)
    (event : Commit (traceWith e sig b) k t p wr xs)
    (number : (procWord (roundSlot first n) x.cpu.external 14).toNat = scalar dir) :
    AttributedThrough (traceWith e sig b) k t p wr xs L ∨
    ReturnedWithHistory w e sig b u ret idle flag (roundSlot first n)
      (procWord (roundSlot first n) x.cpu.external 14) l a t := by
  by_cases known : ∃ q, selected a.cpu.external (roundSlot first n) a.cpu.GPR[6] q dir ∧
      Transport.bootPipe link (traceWith e sig b) l q.val
  · obtain ⟨q,choose,boot⟩ := known
    rcases body h old prev start cov inside.1 lt number choose boot event with
      ⟨j,jd,issue,away,_,issuer,quiet,result⟩ | ⟨m,r,y,pos,lo,hi,out,fr,owned⟩
    · refine .inl ⟨_,j,issuer,fun _ => ⟨?_,result⟩⟩
      intro v jv vt ys prior
      rcases Nat.lt_or_ge v l with vl | lv
      · have small : (procWord (roundSlot first n) x.cpu.external 14).toNat < 4 := by
          rw [number]
          cases dir <;> decide
        obtain ⟨_,saved⟩ := old.atIssue h small jd ⟨issue.call.1,issue.call.2.1⟩ away
        exact quietUntilHandler h saved cut start issue v jv vl ys prior
      exact quiet v lv vt ys prior
    refine .inr ⟨m,r,y,pos,lo,hi,out,fr.peer,fun _ _ => fr.blocked,?_⟩
    intro k' q' side v ys fst lv vr hit
    have source := owned fst lv vr hit
    exact ⟨source.1,fun _ => source.2⟩
  obtain ⟨m,r,y,pos,lo,hi,out,fr,quiet⟩ :=
    other h start number inside.1 (cov.mono lt) event inside.2
      (fun q choose boot => known ⟨q,choose,boot⟩)
  refine .inr ⟨m,r,y,pos,lo,hi,out,fr.peer,fun _ _ => fr.blocked,?_⟩
  intro k' q side v ys fst lv vr hit
  have eq := start.unique fst
  subst k'
  exact (quiet v lv vr q side ys hit).elim

private theorem reachedVector (body : ProcessPipeVector.HistoryWith Sleepers)
    (h : ParkHandler w e sig b u ret idle first n flag d x l a)
    (old : Sleepers w e sig b d x) (le : l ≤ t) (start : FirstUser (traceWith e sig b) k)
    (event : Commit (traceWith e sig b) k t p wr xs)
    (number : procWord (roundSlot first n) x.cpu.external 14 = (if dir then 3 else 2)) :
    AttributedThrough (traceWith e sig b) k t p wr xs L ∨
    ReturnedWithHistory w e sig b u ret idle flag (roundSlot first n)
      (procWord (roundSlot first n) x.cpu.external 14) l a t := by
  obtain ⟨j,m,_,_,op,pos,plan⟩ := body (write := dir) h old start number
  have observe (y : PlatformState)
      (path : Span e sig (ProcessPipeVector.Issued (traceWith e sig b) k j
        (roundSlot first n) dir) l a (t+1) y) :
      AttributedThrough (traceWith e sig b) k t p wr xs L := by
    have source := (path.traced h.facts.actual h.facts.covered).2.2 t le (Nat.lt_succ_self _)
    obtain ⟨rfl,issuer⟩ := source p wr xs event
    exact ⟨_,j,issuer,fun bad => by omega⟩
  rcases plan.until (Nat.le_succ_of_le le) with ⟨r,y,path,lo,hi,out⟩ | ⟨y,path⟩
  · rcases Nat.lt_or_eq_of_le hi with earlier | rfl
    · rw [number]
      exact .inr ⟨m,r,y,pos,by omega,Nat.le_of_lt_succ earlier,out⟩
    exact .inl (observe y path)
  exact .inl (observe y path)

theorem callbackAtTransfer (body : SleepingTransfer) (other : StrongUnselectedRetry)
    (vector : ProcessPipeVector.HistoryWith Sleepers) (rest : OtherCallbacks) :
    CallbackAtTransfer := by
  intro w e sig b u ret idle first n flag d x l a k t p wr xs L h
  dsimp only
  intro old prev cut inside start cov lt event
  obtain ⟨_,saved⟩ := h.entry.saved
  have eligible := saved.number
  simp only [Assembly.Slice.RetryNumber, List.mem_cons, List.not_mem_nil, or_false] at eligible
  rcases eligible with nr | nr | nr | nr | nr | nr
  · exact reachedScalar (dir := false) body other h old prev cut inside start cov lt event
      (by rw [nr]; rfl)
  · exact reachedScalar (dir := true) body other h old prev cut inside start cov lt event
      (by rw [nr]; rfl)
  · exact reachedVector (dir := false) vector h old inside.1 start event nr
  · exact reachedVector (dir := true) vector h old inside.1 start event nr
  · exact .inr (rest h (.inl nr) inside.1 (countChanged h.facts.boot (cov.mono lt) event))
  exact .inr (rest h (.inr nr) inside.1 (countChanged h.facts.boot (cov.mono lt) event))

end Kernel.Proofs.Direct.ProcessPipeVisit
