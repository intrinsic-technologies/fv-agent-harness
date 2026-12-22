import Harness.Proofs.Guarantees.WorkListSteps
import Harness.Proofs.Guarantees.WorkListService
import Harness.Proofs.ProcessResultsListObserved

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

namespace JobChannel.HTTPS.Agent.ProcessResults.ListDir
open _root_.JobChannel.Harness
open Harness.Spec.Headline Harness.Spec.Runtime
open Harness.Proofs.ProcessWorkspace
open Kernel.Spec.Guarantees
open ToolsShared (CPU)
open ResultIO (FileCall ListLoop)

variable {r : KernelRun} {k n i j : Nat} {f : Frame} {a : Tools.Action}
  {live : Live} {root s : CPU} {first : ResultIO.Event}

private def Answer (r : KernelRun) (k : Nat) (a : Tools.Action) (live : Live)
    (root : CPU) (j : Nat) : Prop :=
  ∃ es l t o, j ≤ l ∧ live es l t ∧ ResultIO.Invoke r k a es o ∧
    Output root t (ResultIO.formatted a o)

private theorem earlier {h : Nat} (ord : h ≤ j) (ans : Answer r k a live root j) :
    Answer r k a live root h := by
  obtain ⟨es,l,t,o,le,rest⟩ := ans
  exact ⟨es,l,t,o,Nat.le_trans ord le,rest⟩

private theorem finish {prev : List ResultIO.Event} {ok : Bool} {xs : Bytes}
    {o : ResultIO.Observation} (steps : Steps) (service : WorkList.Service r k n)
    (sess : Session r k n i f a live) (tool : a.tool = .listDir)
    (opened : FileCall r k first (.openFile 2 (Workspace.work a.first) {} 0))
    (fd : first.code r = 2) (calls : ∀ e ∈ prev, FileCall r k e (.listDir 2))
    (seen : ListLoop r k [] prev o)
    (atClose : live (first :: prev) j s) (close : Closing root s a ok xs)
    (fmt : ResultIO.formatted a o =
      (ok, if ok && xs.isEmpty then literal "(empty directory)" else xs)) :
    Answer r k a live root j := by
  obtain ⟨last,t,defer,issued,resume,back⟩ := sess.resume atClose close.request
  have call := service.close tool (sess.past issued) (sess.accepted issued) opened fd calls
    resume close.nr close.fd
  obtain ⟨u,path,result⟩ := steps.done close resume
  obtain ⟨l,le,there⟩ := sess.route back path
  have order := resume.next.order
  refine ⟨_,l,u,o,by omega,there,?_,by rw [fmt]; exact result⟩
  unfold ResultIO.Invoke
  rw [tool]
  exact ⟨first,opened,.inr ⟨fd,prev,last,rfl,seen,call⟩⟩

private theorem loop (steps : Steps) (service : WorkList.Service r k n)
    (files : ProcessView.Files.History large r.state k (k+n))
    (sess : Session r k n i f a live) (tool : a.tool = .listDir)
    (opened : FileCall r k first (.openFile 2 (Workspace.work a.first) {} 0))
    (fd : first.code r = 2) (fuel : Nat)
    (prev : List ResultIO.Event) (pre : List ResultIO.Entry)
    (calls : ∀ x ∈ prev, FileCall r k x (.listDir 2))
    (seen : ∀ tail o, ListLoop r k pre tail o → ListLoop r k [] (prev ++ tail) o)
    (now : live (first :: prev) j s)
    (read : Reading root s a (pre.flatMap ResultIO.listEntry))
    (limit : k+n < j+fuel) :
    Answer r k a live root j := by
  induction fuel generalizing prev pre j s with
  | zero => have := sess.bound now; omega
  | succ fuel ih =>
    obtain ⟨e,t,defer,issued,resume,back⟩ := sess.resume now read.request
    have call := service.listing tool (sess.past issued) (sess.accepted issued) opened fd calls
      resume read.nr read.fd read.ptr read.cap
    have all : ∀ x ∈ prev ++ [e], FileCall r k x (.listDir 2) := by
      intro x hit
      rcases List.mem_append.mp hit with old | new
      · exact calls x old
      · obtain rfl := List.mem_singleton.mp new
        exact call
    have order := resume.next.order
    by_cases neg : e.code r < 0
    · obtain ⟨u,path,close⟩ := steps.failed read resume neg
      obtain ⟨l,le,there⟩ := sess.route back path
      exact earlier (by omega : j ≤ l) (finish steps service sess tool opened fd all
        (seen _ _ (.error call neg)) there close rfl)
    by_cases zero : e.code r = 0
    · obtain ⟨u,path,close⟩ := steps.eof read resume zero
      obtain ⟨l,le,there⟩ := sess.route back path
      exact earlier (by omega : j ≤ l) (finish steps service sess tool opened fd all
        (seen _ _ (.eof call zero)) there close rfl)
    have pos : 0 < e.code r := by omega
    obtain ⟨raw,names,entries,shape,count,bound,data⟩ := observed files resume call pos read.ptr
    obtain ⟨u,path,more⟩ := steps.more read resume pos shape count bound data
    obtain ⟨l,le,there⟩ := sess.route back path
    apply earlier (by omega : j ≤ l)
    refine ih (j := l) (s := u) (prev := prev ++ [e]) (pre := pre ++ names) all ?_ there ?_ (by omega)
    · intro tail o next
      rw [List.append_assoc,List.singleton_append]
      exact seen _ _ (.more call pos entries next)
    · rw [List.flatMap_append]
      exact more

theorem result (steps : Steps) (service : WorkList.Service r k n)
    (files : ProcessView.Files.History large r.state k (k+n)) : Result r k n := by
  intro i f a live j root sess tool start entry
  change Answer r k a live root j
  obtain ⟨s,route,opening⟩ := steps.start entry tool
  obtain ⟨h,le,atOpen⟩ := sess.route start route
  obtain ⟨first,t,defer,issued,resume,back⟩ := sess.resume atOpen opening.request
  obtain ⟨opened,good⟩ := service.opening tool (sess.past issued) (sess.accepted issued)
    resume opening.nr opening.ptr opening.flags opening.md opening.path
  have order := resume.next.order
  by_cases neg : first.code r < 0
  · obtain ⟨u,path,out⟩ := steps.denied opening resume neg
    obtain ⟨l,hi,there⟩ := sess.route back path
    refine ⟨_,l,u,.failed .openFile (first.code r),by omega,there,?_,out⟩
    unfold ResultIO.Invoke
    rw [tool]
    exact ⟨first,opened,.inl ⟨neg,rfl,rfl⟩⟩
  have fd := good (by omega)
  obtain ⟨u,path,read⟩ := steps.first opening resume fd
  obtain ⟨l,hi,there⟩ := sess.route back path
  apply earlier (by omega : j ≤ l)
  exact loop steps service files sess tool opened fd (k+n+1) [] [] (by simp)
    (fun _ _ h => h) there read (by omega)

end JobChannel.HTTPS.Agent.ProcessResults.ListDir
