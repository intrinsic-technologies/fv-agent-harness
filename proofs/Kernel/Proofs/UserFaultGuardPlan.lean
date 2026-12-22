import Kernel.Proofs.UserFaultGuardControl
import Kernel.Proofs.UserFaultHistory
import Kernel.Proofs.UserFaultPlan

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.UserRun (Prior UserMemory)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k l n : Nat}
  {i : Fin 16} {j : Fin 32} {b c : PlatformState} {x y : View} {Q : View → Prop}

theorem Caller.guarded (h : Caller i j x) :
    Journal.Block (steps j) x (Exiting (saved x) i (signal j.val)) := by
  apply Journal.dispatch j h.pc h.sp h.arg _ h.num
  rw [SysTransition.current_load,h.slot]
  rfl

variable [Kernel.Proofs.NetworkConfig]

theorem Journal.matchIst (path : Span e sig (Trap.Guarded Journal.Keep w e sig) k b l c)
    (mt : Direct.Matches y (view c)) (same : Frame Trap.Ist b.cpu.external y.ram) :
    Trap.Matches y (view c) := by
  refine ⟨mt.pc,mt.regs,mt.flags,?_⟩
  rintro p (inp|ist)
  · exact mt.mem p inp
  · exact (Trap.Guarded.frame path p (.inr ist)).trans (same p ist).symm

theorem Context.controlled (h : Context w e b) (he : EnvValid c6iMetalLayout e)
    (proof : Journal.Block n (view b) Q)
    (same : ∀ y, Q y → Frame Trap.Ist b.cpu.external y.ram) :
    Resume.PlanCost e sig (fun l x y obs => Trap.ProtectedStep w e sig l x y obs ∧ RunControl x) n k b (fun _ c =>
      Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Kept b c ∧
        DataKept b c ∧ Trap.Caches b c ∧ ∃ y, Q y ∧ Trap.Matches y (view c)) := by
  have plan := Journal.followControl (k := k) (sig := sig) he h.ready h.back h.segments proof
  apply (plan.history.map (Q := fun l x y obs => Trap.ProtectedStep w e sig l x y obs ∧ RunControl x)
    fun _ _ _ _ _ step => ⟨⟨step.1.1,step.1.2.1,step.1.2.2.mono fun _ hp => .inl hp⟩,step.2⟩).weaken
  rintro l c ⟨path,_,ready,back,keep,data,caches,y,out,mt⟩
  have guardedPath := path.map (Q := Trap.Guarded Journal.Keep w e sig) fun _ _ _ _ _ step => step.1
  exact ⟨ready,back,keep,data,caches,y,out,Journal.matchIst guardedPath mt (same y out)⟩

theorem Context.controlledCall (h : Context w e b) (he : EnvValid c6iMetalLayout e)
    (owner : Owner i b) (call : Caller i j (view b)) :
    Resume.PlanCost e sig (fun l x y obs => Trap.ProtectedStep w e sig l x y obs ∧ RunControl x)
      (steps j) k b (fun _ c => ExitReached w e i j b c) := by
  have same : ∀ y, Exiting (saved (view b)) i (signal j.val) y →
      Frame Trap.Ist b.cpu.external y.ram := by
    intro y run
    refine run.frame.mono ?_
    intro p hit
    unfold Trap.Ist at hit
    unfold Window
    omega
  apply (h.controlled (k := k) (sig := sig) he call.guarded same).weaken
  rintro l c ⟨ready,back,keep,data,caches,y,run,mt⟩
  have exit := call.exit run mt
  have ss := h.stack_eq caches
  have ctx := h.exit owner.root call ready back keep data (caches.cs h.cs) ss exit
  exact ⟨ctx.1,owner.exit keep exit,exit,keep,data,ss⟩

theorem ExitReached.control (h : ExitReached w e i j b c) : RunControl c := by
  refine ⟨fun _ => ?_,h.context.ready.masked⟩
  change inText (view c).pc
  rw [h.run.pc]
  unfold inText
  decide

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
