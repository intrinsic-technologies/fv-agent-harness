import Harness.Proofs.WorkRead.Driver
import Harness.Proofs.WorkRead.Guard
import Harness.Proofs.WorkRead.Slots
import Harness.Proofs.WorkRead.Safe

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

namespace JobChannel.HTTPS.Agent.WorkRead
open _root_.JobChannel.Harness
open Harness.Spec.Headline Harness.Spec.Runtime
open Harness.Proofs.ProcessWorkspace Harness.Proofs.ProcessToolFiles
open Kernel.Spec.Guarantees.ProcessView (Call)
open ProcessResults (Live Entry Request Resume)
open ToolsShared (CPU)

variable {r : KernelRun} {k n i j m pc : Nat} {f : Frame} {a : Tools.Action}
  {live : Live} {s t : CPU} {es : List ResultIO.Event} {e : ResultIO.Event}

open ProcessTools (GuardSession SafeRequest)
open ProcessResults (SavedSlots)
open Kernel.Spec.Guarantees.ProcessView (nr)

structure Replay (r : KernelRun) (k n i : Nat) (f : Frame) (a : Tools.Action) (live : Live) : Prop where
  kernel : JobChannel.HTTPS.Agent.Kernel
  cov : r.Covered (k+n)
  session : GuardSession r k n i f a live
  tool : a.tool = .readFile
  service : Service r k n
  errors : ErrorReplies

def Finished (live : Live) (j : Nat) (s : CPU) : Prop :=
  ∃ es l t result, j ≤ l ∧ live es l t ∧ ProcessResults.Output s t result

theorem Finished.earlier {l : Nat} (h : Finished live l t)
    (le : j ≤ l) (keep : SavedSlots s t) : Finished live j s := by
  obtain ⟨es,m,u,result,bound,now,out⟩ := h
  exact ⟨es,m,u,result,Nat.le_trans le bound,now,out.earlier keep⟩

theorem Replay.finished (d : Replay r k n i f a live)
    (now : live es j s) (reply : Reply s) : Finished live j s := by
  obtain ⟨t,result,path,out⟩ := reply
  obtain ⟨l,le,later⟩ := d.session.route now path
  exact ⟨es,l,t,result,le,later,out⟩

theorem Replay.issue (d : Replay r k n i f a live)
    (now : live es j s) (hi : j < k+n) (call : Call large r.state 1 j) :
    Issue r k n i j f a s :=
  ⟨(d.session.past now).lo,hi,call,(d.session.active now).toSample,d.session.accepted now,d.tool⟩

theorem Replay.answer (d : Replay r k n i f a live)
    (held : Held r k i f a es) (req : AtRead a s)
    (now : live es j s) (hi : j < k+n) (call : Call large r.state 1 j) :
    ∃ ok, Answer r k n i j (.read 2 8192) ok := by
  have issue := d.issue now hi call
  have record := held.record d.kernel (d.cov.mono (Nat.le_of_lt hi)) d.tool
    issue.sample.user (d.session.past now)
  exact d.service.reading issue req.nr req.fd req.size record.1

theorem Replay.openSafe (d : Replay r k n i f a live)
    (now : live es j s) (h : AtOpen a s) : SafeRequest r j a := by
  apply safeOpen d.tool
  rw [nr,(d.session.active now).toSample.rax,h.nr]
  rfl

theorem Replay.closeSafe (d : Replay r k n i f a live)
    (now : live es j s) (h : AtClose a s pc) : SafeRequest r j a := by
  have sample := (d.session.active now).toSample
  exact safeClose (by rw [nr,sample.rax,h.nr]; rfl)
    ((sample.equal.regs.gpr 7).symm.trans h.fd)

theorem Replay.readSafe (d : Replay r k n i f a live) (held : Held r k i f a es)
    (h : AtRead a s) (now : live es j s)
    (hi : j < k+n) (call : Call large r.state 1 j) : SafeRequest r j a := by
  obtain ⟨_,answer⟩ := d.answer held h now hi call
  exact answer.safeRead

end JobChannel.HTTPS.Agent.WorkRead
