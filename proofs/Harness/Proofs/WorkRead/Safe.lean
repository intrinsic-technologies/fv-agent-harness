import Harness.Proofs.WorkRead.ServiceSpec
import Harness.Proofs.ProcessToolsGuardSession
import Harness.Proofs.ProcessToolFds

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

namespace JobChannel.HTTPS.Agent.WorkRead
open _root_.JobChannel.Harness
open Harness.Spec.Headline Harness.Proofs.ProcessToolFiles
open ProcessTools (SafeRequest)
open Kernel.Spec.Guarantees.ProcessView (nr)

variable {r : KernelRun} {k n i j : Nat} {a : Tools.Action} {ok : Bool}

theorem safeOpen (tool : a.tool = .readFile) (number : nr r.state j = 4) :
    SafeRequest r j a := by
  refine ⟨fun _ => by rw [tool]; decide,?_,?_,?_,?_,?_⟩ <;> intro num <;> omega

theorem safeClose (number : nr r.state j = 5) (fd : (r.state j).cpu.GPR[7] = 2) :
    SafeRequest r j a := by
  refine ⟨?_,fun _ => by rw [fd]; decide,?_,?_,?_,?_⟩ <;> intro num <;> omega

theorem safeRead (args : ToolIO.Arguments (r.state j) 1 (.read 2 8192)) :
    SafeRequest r j a := by
  have number : nr r.state j = 0 := args.1
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro num; omega
  · intro num; omega
  · intro num; omega
  · intro num; omega
  · intro num; omega
  · intro _ endpoint
    obtain ⟨o,u,file,_⟩ := args.2.2.1
    have pipe := endpoint_pipe (r := r) endpoint
    have fd : (r.state j).cpu.GPR[7].toNat = 2 := args.2.1
    rw [fd] at pipe
    exact file_not_pipe file pipe

theorem Answer.safeRead (ans : Answer r k n i j (.read 2 8192) ok) :
    SafeRequest r j a := by
  obtain ⟨_,_,issued,_⟩ := ans.receipt
  exact WorkRead.safeRead issued.2.2

end JobChannel.HTTPS.Agent.WorkRead
