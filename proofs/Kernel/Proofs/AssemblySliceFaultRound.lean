import Kernel.Proofs.UserFaultCheckedRound
import Kernel.Proofs.AssemblySliceFaultRoot
import Kernel.Proofs.RunGuardRecurringScheduler

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here)
open Assembly.Slice (LaterUser CheckedTick Costed)
open Kernel.Proofs.Direct.SlotModel.Schedule (RoundEntry Tried roundCost OutsideScan stateWord)
open Kernel.Proofs.Direct.SlotModel.SysTransition (RestoreRoot ControlStep)
open Kernel.Proofs.Direct.SlotModel.FaultDispatch (Resources CleanupStep)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {k cost t : Nat} {i : Fin 16} {o : StepObs}

theorem FaultPick.boundary (h : FaultPick w e sig b k x y i cost t z) :
    SlotModel.FaultDispatch.Context w e z ∧ RoundEntry 0x20749b (view z) ∧
    z.cpu.CR3 = c6iMetalLayout.kernelPml4 ∧ RestoreRoot z.cpu.external none := by
  obtain ⟨v,hv,l,d,j,c,r,a,n,u,scan,_,_,_,orphan,_,_,_,out,_⟩ := h.history
  exact ⟨out.sched.context,out.sched.roundEntry,out.sched.root,orphan.schedulerRoot out⟩

structure FaultRound (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (x y : PlatformState) (i : Fin 16)
    (total l : Nat) (c : PlatformState) : Prop where
  history : ∃ cost t z, FaultPick w e sig b k x y i cost t z ∧
    total = cost + (20 + roundCost 0 z.cpu.external 16 0) ∧
    Span e sig (ControlStep Registry.PC.Journal.kept w e sig) t z l c ∧
    t + (20 + roundCost 0 z.cpu.external 16 0) ≤ l ∧ SlotModel.Kept z c ∧
    SlotModel.DataKept z c ∧ SlotModel.Trap.Caches z c ∧ Frame OutsideScan z.cpu.external c.cpu.external
  checked : Span e sig (CheckedTick w e sig b) (k+1) y l c
  length : k+1+total ≤ l
  ctx : SlotModel.FaultDispatch.Context w e c
  cr3 : c.cpu.CR3 = c6iMetalLayout.kernelPml4
  root : RestoreRoot c.cpu.external none
  tried : Tried false 0 0 0x20749b (view c)
  live : ∀ v, Transport.live ProcessRun.lm c v ↔ v ≠ i ∧ Transport.live ProcessRun.lm x v
  registered : RunService.Registration e sig b l c
  covered : CoveredPrefix e sig b l
  actual : traceWith e sig b l = c
  edges : Span e sig (RunEdge w e sig) 0 b l c

end Kernel.Proofs.Direct.RunGuardCold
