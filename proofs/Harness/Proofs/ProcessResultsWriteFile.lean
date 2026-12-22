import Harness.Proofs.ProcessResultsWriteFileFormat
import Harness.Proofs.ProcessResultsWriteFileHistory

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.ProcessResults.WriteFile
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline
open _root_.JobChannel.Harness
open Harness.Proofs.ProcessWorkWrite (ResultPath writeResult)

variable {r : KernelRun} {k n : Nat}

theorem invoke {s t : CPU} {a : Tools.Action} {f : Frame} {es : List ResultIO.Event}
    (formatter : Format) (prepared : Tools.prepare f = some a) (tag : a.tool = .writeFile)
    (returned : Harness.Proofs.ProcessWorkWrite.Returned r k n s t a es) :
    ∃ u o, Route t u ∧ ResultIO.Invoke r k a es o ∧ Output s u (ResultIO.formatted a o) := by
  obtain ⟨saved,c,events,first,branches⟩ := returned
  obtain ⟨openFail,closedBody⟩ := formatter (s := t) prepared tag
  rcases branches with ⟨no,rfl,h,neg,rc⟩ | ⟨yes,mid,last,rfl,h,fd,rc,range⟩
  · obtain ⟨u,route,out⟩ := openFail h (by rw [rc]; exact neg)
    rw [rc] at out
    refine ⟨u,.failed .openFile (first.code r),route,?_,out.earlier saved⟩
    simp only [Workspace.invoke,tag,Workspace.replace,no,Bool.false_eq_true,ite_false] at events
    simp only [ResultIO.Invoke,tag]
    cases events with
    | cons call _ => exact ⟨first,call.file,.inl ⟨neg,rfl,rfl⟩⟩
  · obtain ⟨u,route,out⟩ := closedBody h range
    rw [rc] at out
    refine ⟨u,afterClose (writeResult r a c mid),route,?_,out.earlier saved⟩
    simp only [Workspace.invoke,tag,Workspace.replace,yes,ite_true] at events
    simp only [ResultIO.Invoke,tag]
    cases events with
    | cons call rest =>
      obtain ⟨body,close⟩ := splitClose rest
      exact ⟨first,call.file,.inr ⟨fd,mid,last,rfl,writes (a := a) (c := c) body,close.file⟩⟩

theorem command (service : ResultPath r k n) (formatter : Format) : Result r k n := by
  intro i f a live j s session tag initial entry
  obtain ⟨es,l,t,order,visit,returned⟩ := service session tag initial entry
  obtain ⟨u,o,route,inv,out⟩ := invoke formatter entry.prepared tag returned
  obtain ⟨m,later,active⟩ := session.route visit route
  exact ⟨es,m,u,o,Nat.le_trans order later,active,inv,out⟩

theorem result (service : ResultPath r k n) (dec : Decimal.GuardedSigned)
    (tail : Edit.GuardedTail) (fail : Stat.GuardedAt207d) : Result r k n :=
  command service (format dec tail fail)

end JobChannel.HTTPS.Agent.ProcessResults.WriteFile
