import Kernel.Proofs.UserMapRunReloadEvent
import Kernel.Proofs.ScheduleRunExitSwitch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.UserMap (ReloadEvent)
open Kernel.Proofs.Direct.Schedule (TrapSwitchCheck)
open Kernel.Proofs.Direct.UserRun (Prior TableFrame)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k l : Nat}
  {b c : PlatformState} {o : StepObs}

def CleanupStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun j x y obs => ReloadEvent w e sig j x y obs ∨ TrapSwitchCheck w e sig none j x y obs

namespace CleanupStep

theorem trap (h : Trap.Checked w e sig k b c o) : CleanupStep w e sig k b c o :=
  .inl (.trap h)

theorem run (h : CleanupStep w e sig k b c o) : RunEdge w e sig k b c o :=
  h.elim ReloadEvent.run TrapSwitchCheck.run

theorem modelReplay (h : CleanupStep w e sig k b c o) : BootPair.ModelReplay w e sig k b := by
  intro _ _ _ _ _ _ ctx
  rcases h with step | step <;> exact step.modelReplay ctx

theorem replays (h : CleanupStep w e sig k b c o) :
    MacLog.Replays e (raiseSignal (sig k) b) :=
  h.elim ReloadEvent.replays TrapSwitchCheck.replays

theorem priv (h : CleanupStep w e sig k b c o) : b.cpu.CPL = 0 ∧ c.cpu.CPL = 0 :=
  h.elim ReloadEvent.priv TrapSwitchCheck.priv

theorem descriptors (h : CleanupStep w e sig k b c o) : TableFrame b c := by
  rcases h with event | (step | sw)
  · exact event.descriptors
  · exact step.descriptors
  · exact .stable sw.ready.world sw.stable

theorem slot (h : CleanupStep w e sig k b c o) (hw : valid w) (s : Fin 16) :
    Frame (c6iMetalLayout.slotRange s).contains b.cpu.external c.cpu.external := by
  rcases h with event | (step | sw)
  · exact event.slot hw s
  · exact step.slot hw s
  · exact sw.stable.mono fun p hp => (NanoTime.slot_outside hw s p hp).1

theorem prior (h : CleanupStep w e sig k b c o) (edge : Edge e sig k b c o) : Prior sig (k+1) c := by
  rcases h with event | (step | sw)
  · exact event.prior
  · exact step.prior
  · obtain ⟨z,_,other,_,carry⟩ := Direct.Schedule.switch_action (i := none)
      sw.control.ready sw.control.clear sw.pc sw.src sw.target
    have eq := (PlatformStepResult.next.inj (edge.symm.trans other)).1
    subst z
    exact Prior.clear fun pending => sw.control.clear (carry pending)

theorem priorBlock (path : Span e sig (CleanupStep w e sig) k b l c) (initial : Prior sig k b) :
    Prior sig l c :=
  path.fold (Prior sig) initial fun _ _ _ _ _ edge h => h.prior edge

theorem tables (path : Span e sig (CleanupStep w e sig) k b l c) : TableFrame b c :=
  path.fold (fun _ d => TableFrame b d) (Frame.refl _) fun _ _ _ _ old _ h =>
    old.trans h.descriptors

theorem slotFrame (path : Span e sig (CleanupStep w e sig) k b l c) (hw : valid w) (s : Fin 16) :
    Frame (c6iMetalLayout.slotRange s).contains b.cpu.external c.cpu.external :=
  path.fold (fun _ d => Frame (c6iMetalLayout.slotRange s).contains b.cpu.external d.cpu.external)
    (.refl _) fun _ _ _ _ old _ h => old.trans (h.slot hw s)

end CleanupStep
end Kernel.Proofs.Direct.SlotModel.FaultDispatch
