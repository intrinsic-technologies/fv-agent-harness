import Kernel.Proofs.AssemblyExecDecision
import Kernel.Proofs.FamilyExecQueueFailure
import Kernel.Proofs.FamilyForkLocalRefused

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (queued_fds queued_filter)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtDispatchEntry)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i : Fin 16} {j k l : Nat} {ip : Addr}

theorem refusalPeerFds {m n : Ram}
    (fr : Frame (fun p => Inputs p ∧ outsidePre i p) m n)
    (v : Fin 16) (ne : v ≠ i) : Frame (fdBytes v) m n := by
  intro p hp
  obtain ⟨inp,out⟩ := queued_fds ne hp
  refine fr p ⟨inp,out,?_⟩
  have := v.isLt
  unfold fdBytes Window at hp
  unfold ExecPreScratch Window
  omega

theorem refusalQueueFrame {m r : Ram}
    (fr : Frame (fun p => Inputs p ∧ outsidePre i p) m r) :
    Frame (fun p => Window 0x62a9c0 22 p ∨ RunService.CounterBytes p ∨
      EgressRun.TxIndices p) m r := by
  obtain ⟨driver,indices⟩ := refusalFrames fr
  intro p hp
  rcases hp with control | counter | index
  · obtain ⟨inp,out⟩ := queued_filter (i := i) control
    refine fr p ⟨inp,out,?_⟩
    unfold Window at control
    unfold ExecPreScratch Window
    omega
  · exact driver p (.inl counter)
  · exact indices p index

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
