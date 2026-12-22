import Kernel.Proofs.PrepMsrKillOrphans
import Kernel.Proofs.ProcessRunExitFrame
import Kernel.Proofs.PrepMsrUserInstrBitmap
import Kernel.Proofs.PrepMsrKillRelease

namespace Kernel.Proofs.Direct.SlotModel.Kill
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.SysTransition (kernelCode)
open Kernel.Proofs.Direct.ProcessRun (lm RoleBytes)
open Kernel.Proofs.Direct.SlotModel.ProcessRun.Orphan
open Kernel.Proofs.Direct.SlotModel.FaultDispatch (CleanupStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j : Nat}
  {p i : Fin 16} {a b c : PlatformState} {o : StepObs}

theorem fixedCode (eq : fixedPart c.cpu = fixedPart (raiseSignal (sig k) b).cpu)
    (old : kernelCode b.cpu.CS) : kernelCode c.cpu.CS := by
  have same : c.cpu.CS = b.cpu.CS := by
    rcases hs : sig k with _ | (_ | _) <;> rw [hs] at eq <;> exact congrArg (·.CS) eq
  rw [same]
  exact old

variable [Kernel.Proofs.NetworkConfig]

theorem trapCode (step : Trap.Checked w e sig k b c o)
    (old : kernelCode b.cpu.CS) : kernelCode c.cpu.CS := by
  rcases step with pause | ⟨_,ret⟩
  · cases pause with
    | enter h => exact .inl (congrArg (·.CS) h.enter.cpu)
    | leave h => exact .inl h.cs
  rw [ret.cacheEq.1]
  exact old

theorem cleanupCode (step : CleanupStep w e sig k b c o)
    (old : kernelCode b.cpu.CS) : kernelCode c.cpu.CS := by
  rcases step with reload | (trap | sw)
  · cases reload with
    | kernel h =>
      rcases h with pause | ⟨_,ret⟩
      · cases pause with
        | enter h =>
          exact .inl (congrArg (·.CS) (stepCpu h.trip.enter (RunNmi.uniform_enter h.prepared).1))
        | leave h => exact .inl h.cs
      exact fixedCode ret.fixed old
    | trap h => exact trapCode h old
    | write h => exact fixedCode h.fixed old
  · exact trapCode trap old
  rw [sw.cs]
  exact old

theorem resumeSlot (path : Span e sig (CleanupStep w e sig) k a j c)
    (sel : Trap.Selected w e p c) (cache : Trap.Caches a c) (data : DataKept a c)
    (src : KernelState a) : SlotModel.Selected w e p c := by
  have code := path.fold (fun _ s => kernelCode s.cpu.CS) src.cs
    (fun _ _ _ _ old _ step => cleanupCode step old)
  exact sel.toSlot ⟨code,cache.ss src.ss,data.segments src.data⟩

theorem InactiveExit.roles (out : InactiveExit w e sig k a p i j b) :
    Frame RoleBytes a.cpu.external b.cpu.external := by
  obtain ⟨_,_,_,rel,clean⟩ := out.splitAt
  exact (rel.guards.mono fun _ h => .inr h).trans (clean.clean.roles stack)

theorem InactiveExit.liveAfter (out : InactiveExit w e sig k a p i j b)
    (mem : Frame Inputs (result b.cpu.external i 9) c.cpu.external) (t : Fin 16) :
    Transport.live lm c t ↔ t ≠ i ∧ Transport.live lm a t := by
  rw [survivors (b := b) (c := c) (final_roles mem) t]
  exact and_congr_right fun _ => (frame_live (c := b) out.roles t).trans
    (frame_live (c := a) (.refl _) t).symm

end Kernel.Proofs.Direct.SlotModel.Kill
