import Kernel.Proofs.ProcessPipeCallWritePhase
import Kernel.Proofs.ProcessPipeCallAttempt

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ProcessPipeCall
open Kernel.Proofs.Direct.PrepCopy
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {b c : PlatformState} {sp ret : Addr} {u l t : Nat} {i : Fin 16}
  {x : View} {p : ProcessView.Rings.Pipe}

theorem WriteVisit.progress (hw : valid w) (sim : Refinement.Match e sig b)
    (cov : CoveredPrefix e sig b u)
    (path : Span e sig (WriteVisit C w e sig x i sp ret) u (traceWith e sig b u) l c)
    (lo : u ≤ t) (hi : t < l)
    (change : ProcessView.Rings.count (traceWith e sig b) (t+1) p ≠
      ProcessView.Rings.count (traceWith e sig b) t p) :
    WriteInProgress x i (row p) sp ret t (traceWith e sig b t)
      (traceWith e sig b (t+1)) (obsWith e sig b t) :=
  WriteVisit.changed hw ((publicAttempt sim cov path).2.2 t lo hi) change

theorem WriteVisit.once (hw : valid w) (sim : Refinement.Match e sig b)
    (cov : CoveredPrefix e sig b u)
    (path : Span e sig (WriteVisit C w e sig x i sp ret) u (traceWith e sig b u) l c)
    (src : DwordCompare.Write.Input i sp ret x) :
    OneChange (traceWith e sig b) p (Pipe.count x.ram (row p)).toNat
      ((Pipe.count x.ram (row p)).toNat + DwordCompare.Write.count x.regs[1]) u l := by
  refine WriteInProgress.once src ?_
  intro t lo hi change
  exact ⟨_,_,WriteVisit.progress hw sim cov path lo hi change⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
