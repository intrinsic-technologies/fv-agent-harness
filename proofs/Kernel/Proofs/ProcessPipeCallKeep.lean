import Kernel.Proofs.ProcessPipeCallReadVisit
import Kernel.Proofs.ProcessPipeCallWriteVisit
import Kernel.Proofs.ProcessPipeCallLive

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ProcessPipeCall
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {b c start : PlatformState} {sp ret : Addr} {u r : Nat} {i p : Fin 16}
  {x : View}

theorem WriteVisit.keeps (hw : valid w) (sim : Refinement.Match e sig b)
    (cov : CoveredPrefix e sig b u)
    (path : Span e sig (WriteVisit C w e sig x i sp ret) u (traceWith e sig b u) r c) :
    Keeps (traceWith e sig b) u r := by
  intro t lo hi
  have h := (publicAttempt sim cov path).2.2 t lo hi
  refine keepNonRow hw h.1.1.1 ?_
  intro _ _ mem hp
  rcases h.1.2.1 with full | ⟨rest,_⟩
  · exact full.1.1 _ _ mem hp.1.phys
  exact rest.1.1 _ _ mem hp.phys

theorem ReadPhase.keeps (hw : valid w) (sim : Refinement.Match e sig b)
    (cov : CoveredPrefix e sig b u)
    (path : Span e sig
      (ReadPhase C (NonRow PhysKeep) w e sig b start i p sp ret u x)
      u (traceWith e sig b u) r c) :
    Keeps (traceWith e sig b) u r := by
  intro t lo hi
  rcases (publicAttempt sim cov path).2.2 t lo hi with full | ⟨_,_,_,_,_,_,_,_,h,_,_⟩
  · exact keepNonRow hw full.1.1.1 (fun _ _ mem hp => full.1.2.1.1.1 _ _ mem hp.1.phys)
  exact keepNonRow hw h.1.1.1 (fun _ _ mem hp => h.1.2.1.1.1 _ _ mem hp.phys)

end Kernel.Proofs.Direct.SlotModel.SysTransition
