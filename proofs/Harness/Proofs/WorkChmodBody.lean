import Harness.Proofs.WorkChmodParent
import Harness.Proofs.ProcessToolsGuardSession
import Harness.Proofs.ProcessResultsEditGuardSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

namespace JobChannel.HTTPS.Agent.WorkChmod
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared ProcessResults Harness.Spec.Headline Harness.Spec.Runtime
open _root_.JobChannel.Harness
open Harness.Proofs.ProcessWorkspace (Paths)

variable {r : KernelRun} {k n : Nat}

private theorem safeRequest {s t : CPU} {m h : Nat} {a : Tools.Action}
    (hit : GuardedTrap s t m) (sample : ProcessTools.Sample r h 1 t) :
    ProcessTools.SafeRequest r h a := by
  have num : Kernel.Spec.Guarantees.ProcessView.nr r.state h = 10 := by
    unfold Kernel.Spec.Guarantees.ProcessView.nr
    rw [sample.rax,hit.nr]
    rfl
  constructor <;> rw [num] <;> intro impossible <;> omega

theorem guardedBody (paths : Paths r k n)
    (history : Kernel.Spec.Guarantees.ProcessView.Files.History large r.state k (k+n))
    (reject : Edit.GuardedReject) (ret : Edit.GuardedChmod) :
    ProcessTools.GuardedBody r k n .chmod := by
  intro i f a live j s session tool start entry
  have body : GuardedChmod r k n := guarded
  obtain ⟨t,_,path,_,endAt⟩ := body.enter entry tool
  cases mode : Workspace.mode a.value with
  | none =>
    rw [mode] at endAt
    obtain ⟨v,tail,out⟩ := reject entry tool mode endAt
    obtain ⟨l,le,done⟩ := session.route start (path.join tail)
    exact ⟨[],l,v,_,le,done,out⟩
  | some m =>
    rw [mode] at endAt
    change GuardedTrap s t m ∧ ProcessResults.Request t 0x225d at endAt
    obtain ⟨hit,request⟩ := endAt
    obtain ⟨l,le,active⟩ := session.route start path
    obtain ⟨e,u,before,atIssue,back,resumed⟩ := session.resume active request
      (fun _ _ _ atTrap _ => safeRequest hit (session.active atTrap).toSample)
    have order := back.next.order
    have bound := back.hi
    have args := body.arguments hit entry paths (session.accepted atIssue) back.before
      back.call (by omega)
    obtain ⟨v,_,p,reply,modeData⟩ := body.returned hit entry history args back
    obtain ⟨w,tail,out⟩ := ret entry tool mode reply modeData
    obtain ⟨last,after,done⟩ := session.route resumed (p.join tail)
    exact ⟨[e],last,w,_,by omega,done,out⟩

end JobChannel.HTTPS.Agent.WorkChmod
