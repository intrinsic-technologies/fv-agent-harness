import Kernel.Proofs.ProcessPipeUnselectedBound
import Kernel.Proofs.ProcessPipeFreshDispatch
import Kernel.Proofs.ProcessBoundary

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j u : Nat} {i : Slot} {ip : Addr} {dir : Bool}

theorem unselectedDispatch (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (atJ : traceWith e sig b j = Checked.Execution.traceWith e sig b j)
    (other : ∀ q, ¬ Endpoint (traceWith e sig b) i j q dir)
    (ju : j < u) (quiet : FreshQuiet (traceWith e sig b) j u)
    (route : DispatchRoute w e sig b j i ip u (traceWith e sig b u)) :
    let s := traceWith e sig b
    ∀ p, selected (s u).cpu.external i (s u).cpu.GPR[6] p dir →
      ¬ Transport.bootPipe link s j p.val := by
  dsimp only
  intro p hit live
  apply other p
  apply endpointOfSelected live
  · rw [atJ]
    exact entry.src.user.system.balanced
  obtain ⟨_,_,_,dispatch,_,_,_,_,_,_,_,fresh,hd,mt⟩ := route
  obtain ⟨fd,_,_⟩ := freshArguments (a := traceWith e sig b u) dispatch.origin fresh hd mt
  have reg : (traceWith e sig b u).cpu.GPR[6] = (traceWith e sig b j).cpu.GPR[7] := by
    rw [atJ]
    exact fd
  rw [reg] at hit
  have fr := quiet.frame (Nat.le_of_lt ju) (Nat.le_refl _)
  exact selectedFrame (FsRun.SameChannels.of_files (fun q hq => (fr q hq).symm)) hit

end Kernel.Proofs.Direct.ProcessPipeCall
