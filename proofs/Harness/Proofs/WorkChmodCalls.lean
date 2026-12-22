import Harness.Proofs.WorkChmodParent
import Harness.Proofs.ProcessResultsEditLocalSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

namespace JobChannel.HTTPS.Agent.WorkChmod
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared ProcessResults Harness.Spec.Headline
open _root_.JobChannel.Harness

variable {s t : CPU}
open Harness.Spec.Runtime (large)
open Harness.Proofs.ProcessWorkspace (DirectVisits Paths rows eventRows)

variable {r : KernelRun} {k n i j : Nat} {f : Frame} {a : Tools.Action} {live : ProcessResults.Live}

private theorem lastRows {es : List ResultIO.Event} {origin : CPU} {result : Bool × Bytes}
    (session : Harness.Proofs.ProcessWorkspace.Session r k n i f a live origin)
    (active : live es j s) (path : ProcessResults.Route s t)
    (out : ProcessResults.Output origin t result) :
    rows r k n (i+1) = eventRows es := by
  rcases session.route active path with stopped | ⟨_,_,atEnd⟩
  · exact stopped.1
  · exact session.finish atEnd out

theorem calls (visits : DirectVisits r k n) (paths : Paths r k n)
    (history : Kernel.Spec.Guarantees.ProcessView.Files.History large r.state k (k+n))
    (badMode : Edit.ChmodRejected) (returned : Edit.ChmodReturned) : Calls r k n := by
  intro i f a current prepared tool
  rcases visits i f a current prepared (by rw [tool]; decide) with
    stop | ⟨live,j,s,session,start,entry⟩
  · exact beforeIssue a stop.1 stop.2
  obtain ⟨t,route,endAt⟩ := beginCall checked entry tool
  rcases session.route start route with stop | ⟨l,_,active⟩
  · exact beforeIssue a stop.1 stop.2
  cases mode : Workspace.mode a.value with
  | none =>
    rw [mode] at endAt
    obtain ⟨v,path,out⟩ := badMode entry tool mode (Exit.reply endAt entry)
    exact rejected tool mode (lastRows session active path out)
  | some md =>
    rw [mode] at endAt
    change WorkChmod.Trap s t md at endAt
    rcases session.resume active (endAt.request entry)
      (fun _ _ _ atTrap _ => endAt.number (session.here atTrap)) with
        stop | ⟨h,_,hi,atIssue,call,next⟩
    · exact beforeIssue a stop.1 stop.2
    have accepted := session.accepted atIssue
    have args := endAt.arguments entry paths (session.here atIssue) accepted call hi
    apply issued tool mode accepted args
    rcases next with stop | ⟨l,u,back,resumed⟩
    · exact stop.1
    obtain ⟨v,path,reply,modeData⟩ := endAt.finish entry history args back
    obtain ⟨w,tail,out⟩ := returned entry tool mode reply modeData
    exact lastRows session resumed (path.join tail) out

end JobChannel.HTTPS.Agent.WorkChmod
