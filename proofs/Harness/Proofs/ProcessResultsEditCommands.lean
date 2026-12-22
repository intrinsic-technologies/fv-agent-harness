import Harness.Proofs.ProcessResultsEditLocalSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace JobChannel.HTTPS.Agent.ProcessResults.Edit
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline
open _root_.JobChannel.Harness

variable {r : KernelRun} {k n : Nat}

private theorem single {op : Workspace.Op} {e : ResultIO.Event} (site : ResultIO.Failure)
    (call : ResultIO.FileCall r k e op) :
    ResultIO.Single r k op site (fun _ => observation site (e.code r) = .changed)
      [e] (observation site (e.code r)) := by
  refine ⟨e,rfl,call,?_⟩
  by_cases neg : e.code r < 0 <;> simp [observation,neg]

theorem chmodCommand (run : ChmodPrefix r k n) (invalid : ChmodRejected)
    (reply : ChmodReturned) : Command r k n .chmod := by
  intro i f a live j s session tool start entry
  have pre := run session tool start entry
  cases mode : Workspace.mode a.value with
  | none =>
    rw [mode] at pre
    obtain ⟨l,t,le,active,stopped⟩ := pre
    obtain ⟨u,route,out⟩ := invalid entry tool mode stopped
    obtain ⟨h,bound,done⟩ := session.route active route
    refine ⟨[],h,u,.badMode,Nat.le_trans le bound,done,?_,out⟩
    simp [ResultIO.Invoke,tool,mode]
  | some m =>
    rw [mode] at pre
    obtain ⟨e,l,t,le,active,ret,bytes⟩ := pre
    obtain ⟨u,route,out⟩ := reply entry tool mode ret bytes
    obtain ⟨h,bound,done⟩ := session.route active route
    refine ⟨[e],h,u,observation .chmod (e.code r),Nat.le_trans le bound,done,?_,out⟩
    simp only [ResultIO.Invoke,tool,mode]
    exact single .chmod ret.file

theorem renameCommand (run : RenamePrefix r k n) (reply : RenameReturned) :
    Command r k n .rename := by
  intro i f a live j s session tool start entry
  obtain ⟨dst,e,l,t,second,le,active,ret,bytes⟩ := run session tool start entry
  obtain ⟨u,route,out⟩ := reply entry tool second ret bytes
  obtain ⟨h,bound,done⟩ := session.route active route
  refine ⟨[e],h,u,observation .rename (e.code r),Nat.le_trans le bound,done,?_,out⟩
  simp only [ResultIO.Invoke,tool]
  exact ⟨dst,second,single .rename ret.file⟩

theorem commandsOfReplies (chmod : ChmodPrefix r k n) (rename : RenamePrefix r k n)
    (invalid : ChmodRejected) (mode : ChmodReturned) (move : RenameReturned) :
    Commands r k n :=
  ⟨chmodCommand chmod invalid mode,renameCommand rename move⟩

end JobChannel.HTTPS.Agent.ProcessResults.Edit
