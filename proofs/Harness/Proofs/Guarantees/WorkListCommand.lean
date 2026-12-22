import Harness.Proofs.Guarantees.WorkListReceipts
import Harness.Proofs.Guarantees.WorkListSteps

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2200000
set_option maxRecDepth 16384

namespace Harness.Proofs.ProcessWorkspace.WorkList
open JobChannel.HTTPS.Agent JobChannel.Harness Harness.Spec.Headline
open JobChannel.HTTPS.Agent.ProcessResults (Live Resume)
open JobChannel.HTTPS.Agent.ProcessResults.ListDir (Steps Records Reading Closing)
open JobChannel.HTTPS.Agent.ToolsShared (CPU)
open JobChannel.CoreTransfer (Resident)
open JobChannel (Bytes)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ResultIO (FileCall)

variable {r : KernelRun} {k n i j : Nat} {a : Tools.Action} {f : Frame} {live : Live}
  {root s : CPU} {first : ResultIO.Event} {prev : List ResultIO.Event} {xs : Bytes} {ok : Bool}

def Positive (r : KernelRun) (k n : Nat) : Prop :=
  ∀ {e s t}, Resume r k n e s t 0x1a8a → FileCall r k e (.listDir 2) → 0 < e.code r →
    JobChannel.Gate.gpr s 6 = 0x100040350 →
    ∃ raw names, Records raw names ∧ e.code r = raw.length ∧ raw.length ≤ 4096 ∧
      Resident t.external 0x100040350 raw

private theorem moreRows (es : List ResultIO.Event) (h l : Nat) :
    eventRows (es ++ [⟨h,l⟩]) = eventRows es ++ [(h,1)] := by
  rw [eventRows,List.map_append]; rfl

private theorem finish (d : Inputs r k n) (steps : Steps) (session : Session r k n i f a live root)
    (dir : a.tool = .listDir) (opened : FileCall r k first (openOp a)) (val : first.code r = 2)
    (prior : ∀ e ∈ prev, FileCall r k e (.listDir 2))
    (before : BeforeClose r k n i a (eventRows (first :: prev)))
    (here : live (first :: prev) j s) (last : Closing root s a ok xs) :
    Invocation r k n i a := by
  have prep := fun h (_ : j ≤ h) (hi : h < k+n) (atH : live (first :: prev) h s)
      (call : Kernel.Spec.Guarantees.ProcessView.Call Harness.Spec.Runtime.large r.state 1 h) =>
    prepareClose d hi call (session.accepted atH) dir (session.here atH) (session.past atH)
      opened val prior last.nr last.fd
  rcases session.resume here last.request (fun h le hi atH call =>
      fileNumber_of_arguments (prep h le hi atH call).args) with stop | ⟨h,le,hi,atH,call,next⟩
  · exact before.stopped dir stop.1 stop.2
  have recpt := (prep h le hi atH call).receipt
  apply before.closed dir (ok := okAt r (k+n) h) recpt
  rcases next with stop | ⟨l,t,res,atT⟩
  · exact stop.1
  obtain ⟨u,path,out⟩ := steps.done last res
  rcases session.route atT path with stop | ⟨_,_,atU⟩
  · exact stop.1.trans (moreRows _ _ _)
  · exact (session.finish atU out).trans (moreRows _ _ _)

private theorem reading (d : Inputs r k n) (steps : Steps) (positive : Positive r k n)
    (session : Session r k n i f a live root) (dir : a.tool = .listDir)
    (opened : FileCall r k first (openOp a)) (val : first.code r = 2)
    (fuel : Nat) :
    ∀ {j s prev xs}, k+n < j+fuel →
      (∀ e ∈ prev, FileCall r k e (.listDir 2)) →
      Loop r k n i a (eventRows (first :: prev)) →
      live (first :: prev) j s → Reading root s a xs → Invocation r k n i a := by
  induction fuel with
  | zero =>
    intro j s prev xs bound _ _ here _
    have := session.bound here
    omega
  | succ fuel ih =>
    intro j s prev xs bound prior running here req
    have prep := fun h (_ : j ≤ h) (hi : h < k+n) (atH : live (first :: prev) h s)
        (call : Kernel.Spec.Guarantees.ProcessView.Call Harness.Spec.Runtime.large r.state 1 h) =>
      prepareList d hi call (session.accepted atH) dir (session.here atH) (session.past atH)
        opened val prior req.nr req.fd req.cap
    rcases session.resume here req.request (fun h le hi atH call =>
        fileNumber_of_arguments (prep h le hi atH call).args) with stop | ⟨h,le,hi,atH,call,next⟩
    · exact running.stopped dir stop.1 stop.2
    have ready := prep h le hi atH call
    have last := running.last (ok := okAt r (k+n) h) ready.receipt
    rcases next with stop | ⟨l,t,res,atT⟩
    · exact last.stopped dir stop.1 stop.2
    obtain ⟨file,sign⟩ := ready.resumed (e := ⟨h,l⟩) d res
    have prior' : ∀ x ∈ prev ++ [⟨h,l⟩], FileCall r k x (.listDir 2) := by
      intro x hit
      rcases List.mem_append.mp hit with earlier | endHit
      · exact prior x earlier
      · obtain rfl := List.mem_singleton.mp endHit; exact file
    have length : h < l := res.next.order
    rcases Int.lt_trichotomy (ResultIO.Event.code ⟨h,l⟩ r) 0 with neg | zero | pos
    · obtain ⟨u,path,close⟩ := steps.failed req res neg
      rw [← moreRows _ h l] at last
      rcases session.route atT path with stop | ⟨_,_,atU⟩
      · exact last.stopped dir stop.1 stop.2
      · exact finish d steps session dir opened val prior' last atU close
    · obtain ⟨u,path,close⟩ := steps.eof req res zero
      rw [← moreRows _ h l] at last
      rcases session.route atT path with stop | ⟨_,_,atU⟩
      · exact last.stopped dir stop.1 stop.2
      · exact finish d steps session dir opened val prior' last atU close
    · obtain ⟨raw,names,records,count,small,data⟩ := positive res file pos req.ptr
      obtain ⟨u,path,again⟩ := steps.more req res pos records count small data
      have success := ready.receipt
      rw [sign.mpr (Int.le_of_lt pos)] at success
      have running' := running.more success
      rw [← moreRows _ h l] at running'
      rcases session.route atT path with stop | ⟨m,after,atU⟩
      · exact running'.stopped dir stop.1 stop.2
      · exact ih (j := m) (by omega) prior' running' atU again

theorem listings (d : Inputs r k n) (visits : DirectVisits r k n) (steps : Steps)
    (positive : Positive r k n) : Listings r k n := by
  intro i f a hit parsed dir
  rcases visits i f a hit parsed (by rw [dir]; decide) with stop | ⟨live,j,s,session,here,entry⟩
  · exact notStarted stop.1 stop.2
  obtain ⟨b,path,req⟩ := steps.start entry dir
  rcases session.route here path with stop | ⟨m,_,atB⟩
  · exact notStarted stop.1 stop.2
  have prep := fun h (_ : m ≤ h) (hi : h < k+n) (atH : live [] h b)
      (call : Kernel.Spec.Guarantees.ProcessView.Call Harness.Spec.Runtime.large r.state 1 h) =>
    prepareOpen d (session.past atH).lo hi call (session.accepted atH) dir (session.here atH)
      req.nr req.ptr req.flags req.md req.path
  rcases session.resume atB req.request (fun h le hi atH call =>
      fileNumber_of_arguments (prep h le hi atH call).args) with stop | ⟨h,le,hi,atH,call,next⟩
  · exact notStarted stop.1 stop.2
  have ready := prep h le hi atH call
  have recpt := ready.receipt
  rcases next with stop | ⟨l,t,res,atT⟩
  · cases result : okAt r (k+n) h <;> rw [result] at recpt
    · exact denied dir recpt stop.1
    · exact (started recpt).stopped dir stop.1 stop.2
  obtain ⟨opened,sign⟩ := ready.resumed (e := ⟨h,l⟩) d res
  rcases Int.lt_or_le (ResultIO.Event.code ⟨h,l⟩ r) 0 with neg | nonneg
  · have failed : okAt r (k+n) h = false := Bool.eq_false_iff.mpr
      fun ok => Int.not_le.mpr neg (sign.mp ok)
    rw [failed] at recpt
    obtain ⟨v,route,out⟩ := steps.denied req res neg
    rcases session.route atT route with stop | ⟨_,_,atV⟩
    · exact denied dir recpt stop.1
    · exact denied dir recpt (session.finish atV out)
  · have val := ((service d).opening dir (session.past atH) (session.accepted atH)
      res req.nr req.ptr req.flags req.md req.path).2 nonneg
    rw [sign.mpr nonneg] at recpt
    have running := started recpt
    obtain ⟨v,route,read⟩ := steps.first req res val
    rcases session.route atT route with stop | ⟨p,_,atV⟩
    · exact running.stopped dir stop.1 stop.2
    · exact reading d steps positive session dir opened val (k+n+1)
        (j := p) (prev := []) (by omega) (by simp) running atV read

end Harness.Proofs.ProcessWorkspace.WorkList
