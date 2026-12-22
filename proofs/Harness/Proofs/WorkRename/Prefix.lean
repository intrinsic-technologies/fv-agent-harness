import Harness.Proofs.WorkRename.Call
import Harness.Proofs.WorkRename.Return
import Harness.Proofs.ProcessResultsEditSpec
import Harness.Proofs.ProcessResultsSlots

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

namespace JobChannel.HTTPS.Agent.WorkRename
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared ProcessResults Harness.Spec.Headline Harness.Spec.Runtime
open _root_.JobChannel.Harness
open Harness.Proofs.ProcessWorkspace (Paths)

variable {r : KernelRun} {k n : Nat} {a : Tools.Action} {f : Frame} {q : Tools.Path}
  {s t u v : CPU} {e : ResultIO.Event}

theorem Issue.returned (h : Issue s t a q) (entry : Entry s f a)
    (files : Kernel.Spec.Guarantees.ProcessView.Files.History large r.state k (k+n))
    (args : ToolIO.Arguments (r.state e.issue) 1 (op a q)) (back : Resume r k n e t v 0x225d) :
    ∃ u, ProcessResults.Route v u ∧ ProcessTools.Path ProcessTools.OffGate v u ∧
      Edit.Returned r k e (op a q) s u 0x19e6 a ∧
      Resident u.external 0x100040220 (ToolsArgs.outputs a).second := by
  have hi := entry.space.2
  have sp : stackPtr v = stackPtr t := back.kept 4 (by decide) (by decide) (by decide) (by decide)
  have unchanged : Changed t.external v.external (fun _ => False) :=
    back.frame.widen fun x bad => h.empty x bad
  obtain ⟨u,path,rd,ip,frame,rsp,_,result⟩ :=
    h.trap.leave entry.low (by omega) entry.buf.image back.ready back.ip sp unchanged
  obtain ⟨first,second⟩ := h.resident entry frame
  have lo := entry.low
  have buf : PartialReply u [] := entry.buf.move frame (by unfold Spills; intros; omega)
  have file := fileCall (e := e) (a := a) (q := q) files back.lo back.hi back.call back.next args
  have slots := SavedSlots.ofChange entry.space rsp frame (by unfold Spills; intros; omega)
  refine ⟨u,.ofLocal path,guards.2 path,⟨⟨slots,rd,ip,buf⟩,file,?_,first⟩,second⟩
  rw [result,back.result]

theorem guardedRename : GuardedRename r k n := by
  constructor
  · intro s f a entry tool
    obtain ⟨t,q,h⟩ := issue entry tool
    exact ⟨t,q,h,h.route,h.guarded.1,h.guarded.2,h.request entry⟩
  · intro s t f a q i j h entry paths accepted here call hi
    exact h.arguments entry paths here accepted call hi
  · intro s t u f a q e h entry files args resume
    exact h.returned entry files args resume

theorem renamePrefix
    (files : Kernel.Spec.Guarantees.ProcessView.Files.History large r.state k (k+n))
    (paths : Paths r k n) : Edit.RenamePrefix r k n := by
  intro i f a live j s session tool start entry
  obtain ⟨t,q,h⟩ := issue entry tool
  obtain ⟨b,jb,trap⟩ := session.route start h.route
  obtain ⟨event,v,be,issued,back,resumed⟩ := session.resume trap (h.request entry)
  have args := h.arguments entry paths back.before (session.accepted issued) back.call
    (Nat.lt_of_lt_of_le back.next.order back.hi)
  obtain ⟨u,path,_,reply,second⟩ := h.returned entry files args back
  obtain ⟨l,le,last⟩ := session.route resumed path
  exact ⟨q,event,l,u,h.second,Nat.le_trans (Nat.le_trans jb be)
    (Nat.le_trans (Nat.le_of_lt back.next.order) le),last,reply,second⟩

end JobChannel.HTTPS.Agent.WorkRename
