import Harness.Proofs.WorkRead.Replay
import Harness.Proofs.WorkRead.Loop
import Harness.Proofs.WorkRead.Open

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

namespace JobChannel.HTTPS.Agent.WorkRead
open _root_.JobChannel.Harness
open Harness.Spec.Headline Harness.Spec.Runtime
open Harness.Proofs.ProcessWorkspace Harness.Proofs.ProcessToolFiles
open Kernel.Spec.Guarantees.ProcessView (Call)
open ProcessResults (Live Entry Request Resume Route)
open ToolsShared (CPU)

variable {r : KernelRun} {k n i j m pc : Nat} {f : Frame} {a : Tools.Action}
  {live : Live} {s t : CPU} {es : List ResultIO.Event} {e : ResultIO.Event}

theorem Replay.close (d : Replay r k n i f a live)
    (now : live es j s) (seg : Segment s t) (req : AtClose a t pc) :
    Finished live j s := by
  obtain ⟨l,le,cur⟩ := d.session.route now seg.path
  obtain ⟨e,u,lo,_,res,later⟩ := d.session.resume cur req.request
    (fun _ _ _ here _ => d.closeSafe here req)
  have reply := closeReply d.errors req res
  exact (d.finished later reply).earlier (Nat.le_trans le (Nat.le_trans lo
    (Nat.le_of_lt res.next.order))) (seg.saved.trans (req.slots res))

theorem Replay.read (d : Replay r k n i f a live)
    (fuel : Nat) (left : k+n ≤ j+fuel)
    (now : live es j s) (held : Held r k i f a es)
    (seg : Segment s t) (req : AtRead a t) : Finished live j s := by
  induction fuel using Nat.strongRecOn generalizing j es s t with
  | ind fuel ih =>
    obtain ⟨l,le,cur⟩ := d.session.route now seg.path
    obtain ⟨e,u,lo,issued,res,later⟩ := d.session.resume cur req.request
      (fun _ _ hi here call => d.readSafe held req here hi call)
    have order := res.next.order
    have hi := res.hi
    refine Finished.earlier (l := e.resume) ?_ (by omega) (seg.saved.trans (req.slots res))
    by_cases neg : e.code r < 0
    · obtain ⟨v,off,go,close⟩ := failed req res neg
      exact d.close later go close
    obtain ⟨_,ans⟩ := d.answer held req issued (Nat.lt_of_lt_of_le order hi) res.call
    have file : ResultIO.FileCall r k e (.read 2 8192) := (ans.returned _ hi res.next).1
    rcases WorkRead.read req res file (Int.le_of_not_gt neg) with
      ⟨v,go,again⟩ | ⟨v,off,go,close⟩
    · exact ih (k+n-e.resume) (by omega) (j := e.resume) (by omega) later
        (held.read file) go again
    · exact d.close later go close

theorem Replay.start (d : Replay r k n i f a live) (now : live [] j s) (entry : Entry s f a) :
    Finished live j s := by
  obtain ⟨t,seg,req⟩ := WorkRead.start openTrap entry d.tool
  obtain ⟨l,le,cur⟩ := d.session.route now seg.path
  obtain ⟨e,u,lo,issued,res,later⟩ := d.session.resume cur req.request
    (fun _ _ _ here _ => d.openSafe here req)
  have order := res.next.order
  refine Finished.earlier (l := e.resume) ?_ (by omega) (seg.saved.trans (req.slots res))
  by_cases neg : e.code r < 0
  · exact d.finished later (deniedReply d.errors req res neg)
  have issue := d.issue issued (Nat.lt_of_lt_of_le order res.hi) res.call
  obtain ⟨_,ans⟩ := d.service.opening issue req.nr req.path req.flags req.mode req.ctx.first
  obtain ⟨file,sign,value⟩ := ans.returned _ res.hi res.next
  have fd := value _ rfl (sign.mpr (Int.le_of_not_gt neg))
  obtain ⟨v,go,firstRead⟩ := first req res fd
  exact d.read (k+n) (by omega) later (Held.start (e := e) issue.accepted file fd) go firstRead

theorem body (kernel : JobChannel.HTTPS.Agent.Kernel) (cov : r.Covered (k+n))
    (service : Service r k n) (errors : ErrorReplies) :
    ProcessTools.GuardedBody r k n .readFile := by
  intro i f a live j s session tool now entry
  exact Replay.start ⟨kernel,cov,session,tool,service,errors⟩ now entry

end JobChannel.HTTPS.Agent.WorkRead
