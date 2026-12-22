import Harness.Proofs.Guarantees.WorkListBodySpec
import Harness.Proofs.Guarantees.WorkListCommand
import Harness.Proofs.Guarantees.WorkListGuardSpec
import Harness.Proofs.Guarantees.WorkListNext
import Harness.Proofs.ProcessResultsListGuard

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ProcessResults.ListDir
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline
open Harness.Proofs.ProcessWorkspace.WorkList (Traces)

private theorem safeMovement : Movement Safe where
  inside h := safeLocal h
  join h g := h.join g

private theorem safeRoute {s t : CPU} (p : Safe s t) : Route s t := by
  induction p with
  | nil => exact .nil _
  | cons _ step _ ih => exact .cons step ih

private theorem withRoute {s : CPU} {Q : CPU → Prop}
    (h : ∃ t, Safe s t ∧ Q t) : ∃ t, Safe s t ∧ Route s t ∧ Q t := by
  obtain ⟨t,p,post⟩ := h
  exact ⟨t,p,safeRoute p,post⟩

private theorem safeBatch (h : GuardedBatch) : OnBatch Safe := by
  intro s xs raw names site room buf records pos short data idx len base ptr
  obtain ⟨t,path,_,rest⟩ := h site room buf records pos short data idx len base ptr
  exact ⟨t,path,rest⟩

private theorem safeClosed (h : GuardedClosed) : OnClosed Safe := by
  intro s xs ok site room space frame flag buf
  obtain ⟨t,path,_,out⟩ := h (xs := xs) (ok := ok) site room space frame flag buf
  exact ⟨t,path,out⟩

theorem guardedSteps (tr : Traces) (batch : GuardedBatch) (denied : GuardedDenied)
    (failed : GuardedFailed) (closed : GuardedClosed) : GuardedSteps where
  start entry dir := withRoute (startVia safeMovement tr entry dir)
  denied h res neg := withRoute (h.failureVia safeMovement tr denied res neg)
  first h res fd := withRoute (h.successVia safeMovement tr res fd)
  more h res pos records count short data :=
    withRoute (h.moreVia safeMovement tr (safeBatch batch) res pos records count short data)
  eof h res zero := withRoute (h.eofVia safeMovement tr res zero)
  failed h res neg := withRoute (h.failedVia safeMovement tr failed res neg)
  done h res := withRoute (h.doneVia (P := Safe) (safeClosed closed) res)

end JobChannel.HTTPS.Agent.ProcessResults.ListDir

namespace JobChannel.HTTPS.Agent.ProcessResults.ListDir
open JobChannel.Gate (gpr)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open _root_.JobChannel.Harness
open Harness.Spec.Headline
open Harness.Proofs.ProcessWorkspace
open ProcessTools (GuardSession SafeRequest Sample)
open ToolsShared (CPU)
open ResultIO (FileCall)
open Kernel.Spec.Guarantees.ProcessView (nr)

variable {r : KernelRun} {k n i j : Nat} {live : Live} {a : Tools.Action} {f : Frame}
  {root s : CPU} {xs : Bytes} {ok : Bool} {first : ResultIO.Event} {es : List ResultIO.Event}

private theorem safeIssue (here : Sample r j 1 s) (dir : a.tool = .listDir)
    (call : gpr s 0 = 4 ∨ gpr s 0 = 11 ∨ (gpr s 0 = 5 ∧ gpr s 7 = 2)) :
    SafeRequest r j a := by
  have actual : nr r.state j = 4 ∨ nr r.state j = 11 ∨
      (nr r.state j = 5 ∧ (r.state j).cpu.GPR[7].toNat = 2) := by
    unfold nr
    rw [here.rax]
    rcases call with op | read | ⟨close,fd⟩
    · exact .inl (by rw [op]; rfl)
    · exact .inr (.inl (by rw [read]; rfl))
    · have reg : (r.state j).cpu.GPR[7] = 2 := (here.equal.regs.gpr 7).symm.trans fd
      exact .inr (.inr ⟨by rw [close]; rfl,by rw [reg]; rfl⟩)
  refine ⟨fun _ => by rw [dir]; decide,?_,?_,?_,?_,?_⟩
  · intro eq; omega
  all_goals intro eq; exfalso; omega

private def Reached (live : Live) (root : CPU) (j : Nat) : Prop :=
  ∃ es l t result, j ≤ l ∧ live es l t ∧ Output root t result

private theorem Reached.before {m : Nat} (h : Reached live root j) (le : m ≤ j) :
    Reached live root m := by
  obtain ⟨events,l,t,result,after,rest⟩ := h
  exact ⟨events,l,t,result,Nat.le_trans le after,rest⟩

private theorem guardClose (paths : GuardedSteps) (session : GuardSession r k n i f a live)
    (dir : a.tool = .listDir) (here : live es j s) (close : Closing root s a ok xs) :
    Reached live root j := by
  obtain ⟨e,t,le,_,res,back⟩ := session.resume here close.request
    (fun _ _ _ atCall _ => safeIssue (session.active atCall).toSample dir
      (.inr (.inr ⟨close.nr,close.fd⟩)))
  obtain ⟨u,path,_,out⟩ := paths.done close res
  obtain ⟨l,after,there⟩ := session.route back path
  have order := res.next.order
  exact ⟨_,l,u,_,by omega,there,out⟩

private theorem guardRead (paths : GuardedSteps) (service : WorkList.Service r k n)
    (positive : WorkList.Positive r k n) (session : GuardSession r k n i f a live)
    (dir : a.tool = .listDir) (opened : FileCall r k first (.openFile 2 (Workspace.work a.first) {} 0))
    (fd : first.code r = 2) (fuel : Nat) (prev : List ResultIO.Event)
    (calls : ∀ x ∈ prev, FileCall r k x (.listDir 2))
    (here : live (first :: prev) j s) (read : Reading root s a xs)
    (bound : k+n < j+fuel) : Reached live root j := by
  induction fuel generalizing prev j s xs with
  | zero => have := session.bound here; omega
  | succ fuel ih =>
    obtain ⟨e,t,le,issue,res,back⟩ := session.resume here read.request
      (fun _ _ _ atCall _ => safeIssue (session.active atCall).toSample dir (.inr (.inl read.nr)))
    have order := res.next.order
    rcases Int.lt_trichotomy (e.code r) 0 with neg | zero | pos
    · obtain ⟨u,path,_,close⟩ := paths.failed read res neg
      obtain ⟨l,after,there⟩ := session.route back path
      exact (guardClose paths session dir there close).before (by omega)
    · obtain ⟨u,path,_,close⟩ := paths.eof read res zero
      obtain ⟨l,after,there⟩ := session.route back path
      exact (guardClose paths session dir there close).before (by omega)
    · have file := service.listing dir (session.past issue) (session.accepted issue) opened fd
        calls res read.nr read.fd read.ptr read.cap
      obtain ⟨raw,names,shape,count,short,data⟩ := positive res file pos read.ptr
      obtain ⟨u,path,_,more⟩ := paths.more read res pos shape count short data
      obtain ⟨l,after,there⟩ := session.route back path
      have prior : ∀ x ∈ prev ++ [e], FileCall r k x (.listDir 2) := by
        intro x hit
        rcases List.mem_append.mp hit with old | current
        · exact calls x old
        · obtain rfl := List.mem_singleton.mp current
          exact file
      exact (ih (j := l) (s := u) (prev := prev ++ [e]) prior there more (by omega)).before (by omega)

theorem guardedBody (paths : GuardedSteps) (service : WorkList.Service r k n)
    (positive : WorkList.Positive r k n) : Visits r k n := by
  intro i f a live j root session dir here entry
  change Reached live root j
  obtain ⟨s,path,_,req⟩ := paths.start entry dir
  obtain ⟨m,le,atOpen⟩ := session.route here path
  obtain ⟨first,t,later,issue,res,back⟩ := session.resume atOpen req.request
    (fun _ _ _ atCall _ => safeIssue (session.active atCall).toSample dir (.inl req.nr))
  have order := res.next.order
  rcases Int.lt_or_le (first.code r) 0 with neg | good
  · obtain ⟨u,fail,_,out⟩ := paths.denied req res neg
    obtain ⟨l,after,there⟩ := session.route back fail
    exact ⟨_,l,u,_,by omega,there,out⟩
  · obtain ⟨opened,value⟩ := service.opening dir (session.past issue) (session.accepted issue)
      res req.nr req.ptr req.flags req.md req.path
    have fd := value good
    obtain ⟨u,nextPath,_,read⟩ := paths.first req res fd
    obtain ⟨l,after,there⟩ := session.route back nextPath
    exact (guardRead paths service positive session dir opened fd (k+n+1) [] (by simp)
      there read (by omega)).before (by omega)

end JobChannel.HTTPS.Agent.ProcessResults.ListDir
