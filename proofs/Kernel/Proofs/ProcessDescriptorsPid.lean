import Kernel.Proofs.ProcessDescriptorsKeep
import Kernel.Proofs.SysTransitionPidCut

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192

namespace Kernel.Proofs.Direct.ProcessDescriptors
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Proofs.Checked.Execution Kernel.Spec.Statement
open Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall PidStep)

variable {a : KernelArtifact} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d : PlatformState} {j k n : Nat} {i : Fin 16} {ip : Addr}

theorem Fixed.registry (h : IssuedCall w e sig b j i n ip)
    (steps : Span e sig (Registry.PC.protect (SlotModel.TrapLanding.Debug.Logged.Checked w e sig))
      (j+1) (traceWith e sig b (j+1)) k d)
    (old : Fixed a (traceWith e sig b) j) : Fixed a (traceWith e sig b) k :=
  (old.call ⟨j,Nat.le_refl _,h.call.entered.1⟩ h).files_span
    ⟨j,Nat.le_succ _,h.call.entered.1⟩ rfl h.covered steps fun hit => hit.1.1.files

theorem Fixed.pidRegistry (h : IssuedCall w e sig b j i n ip)
    (path : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k c)
    (old : Fixed a (traceWith e sig b) j) : Fixed a (traceWith e sig b) k :=
  (old.call ⟨j,Nat.le_refl _,h.call.entered.1⟩ h).files_span
    ⟨j,Nat.le_succ _,h.call.entered.1⟩ rfl h.covered path fun hit => PidStep.files hit

end Kernel.Proofs.Direct.ProcessDescriptors

namespace Kernel.Proofs.Direct.BlockFrame
open X86.Machine Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedCall PidStep)
variable {j k : Nat} {e : PlatformEnv} {sig : SignalSchedule} {init b : PlatformState} {i : Slot}

theorem Mutator.pid {w : InitialWorld} {n : Nat} {ip : Addr}
    (call : IssuedCall w e sig init j i n ip)
    (path : Span e sig (PidStep w e sig) (j+1) (traceWith e sig init (j+1)) k b)
    (num : nr (traceWith e sig init) j ∈ [4,5,23,27,28,29]) :
    Mutator (traceWith e sig init) i k := by
  have le := path.fold (fun u _ => j+1 ≤ u) (Nat.le_refl _) (fun _ _ _ _ h _ _ => Nat.le.step h)
  refine ⟨j,le,call.start.origin.entered,num,?_⟩
  intro t lo hi
  have hit := (path.traced rfl call.covered).2.2 t lo hi
  rw [(PidStep.tick hit init).kernel]
  decide

end Kernel.Proofs.Direct.BlockFrame
