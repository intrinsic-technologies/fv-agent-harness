import Kernel.Proofs.AssemblySliceFaultDecision
import Kernel.Proofs.UserFaultAfterScan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (ControlStep)
open Kernel.Proofs.Direct.SlotModel.FaultDispatch (CleanupStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b x y c : PlatformState}
  {k total l : Nat} {i : Fin 16}

theorem checkedSlots {P : Check} {j n : Nat} {a d : PlatformState}
    (path : Span e sig P j a n d) (step : ∀ {k a c o}, P k a c o → SlotModel.Trap.Checked w e sig k a c o)
    (hw : valid w) (u : Fin 16) :
    Frame (c6iMetalLayout.slotRange u).contains a.cpu.external d.cpu.external :=
  path.fold (fun _ s => Frame (c6iMetalLayout.slotRange u).contains a.cpu.external s.cpu.external) (.refl _)
    fun _ _ _ _ old _ h => old.trans ((step h).slot hw u)

theorem checkedTables {P : Check} {j n : Nat} {a d : PlatformState}
    (path : Span e sig P j a n d) (step : ∀ {k a c o}, P k a c o → SlotModel.Trap.Checked w e sig k a c o) :
    UserRun.TableFrame a d :=
  SlotModel.Trap.Checked.tables (path.map fun _ _ _ _ _ h => step h)

theorem FaultDecision.tables (h : FaultDecision w e sig b k x y i total l c)
    (tables : UserRun.TableFrame b x) : UserRun.TableFrame b c := by
  obtain ⟨_,_,_,_,round,_,exit,_⟩ := h.history
  obtain ⟨_,_,_,pick,_,span,_⟩ := round.history
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,orphan,_,_,_,after,_⟩ := pick.history
  have toPick := orphan.schedulerTables after
  have toRound := checkedTables (w := w) span fun s => s.1.1
  have toExit := checkedTables (w := w) exit fun s => s.1.1
  exact ((tables.trans toPick).trans toRound).trans toExit

theorem FaultDecision.memory (h : FaultDecision w e sig b k x y i total l c) :
    UserRun.UserMemory c.cpu.external := by
  obtain ⟨_,_,_,_,round,_,exit,_⟩ := h.history
  obtain ⟨_,_,_,pick,_,span,_⟩ := round.history
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,orphan,_,_,_,after,_⟩ := pick.history
  have hw : valid w := h.ctx.ready.world
  have start := orphan.out.machine.memory
  have desc : UserRun.TableFrame _ c :=
    (((CleanupStep.tables after.scan).trans (checkedTables (w := w) after.tail fun s => s.1)).trans
      (checkedTables (w := w) span fun s => s.1.1)).trans (checkedTables (w := w) exit fun s => s.1.1)
  refine ⟨h.ctx.holes,start.installed.frame desc.fields,h.ctx.back,h.ctx.ready.backed,fun u => ?_⟩
  exact (start.slots u).frame ((((CleanupStep.slotFrame after.scan hw u).trans
    (checkedSlots (w := w) after.tail (fun s => s.1) hw u)).trans
    (checkedSlots (w := w) span (fun s => s.1.1) hw u)).trans
    (checkedSlots (w := w) exit (fun s => s.1.1) hw u))

end Kernel.Proofs.Direct.RunGuardCold
