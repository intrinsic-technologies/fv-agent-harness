import Kernel.Proofs.ScheduleRunIdleTrap
import Kernel.Proofs.AssemblySliceFaultRoot
import Kernel.Proofs.BootContinuationRecurring
import Kernel.Proofs.UserFaultRegistration

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (CheckedTick Costed)
open Kernel.Proofs.Direct.SlotModel.Schedule (IdlePoll ScanReturn IdleOutside skipWord stateWord
  scanFirst roundCost)
open Kernel.Proofs.Direct.SlotModel.SysTransition (ControlStep RestoreRoot)
open Kernel.Proofs.Direct.SlotModel.FaultDispatch (CleanupStep idle_scan)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x c : PlatformState} {k l : Nat} {ret : Addr}

structure Vacant (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (k : Nat) (x : PlatformState) : Prop where
  boot : Booted pin w e b
  ctx : SlotModel.FaultDispatch.Context w e x
  cr3 : x.cpu.CR3 = c6iMetalLayout.kernelPml4
  root : RestoreRoot x.cpu.external none
  empty : ∀ v, skipWord x.cpu.external v
  registered : RunService.Registration e sig b k x
  covered : CoveredPrefix e sig b k
  actual : traceWith e sig b k = x
  edges : Span e sig (RunEdge w e sig) 0 b k x

def EmptyPoll (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) :
    Resume.Post := fun k x => Vacant w e sig b k x ∧ ∃ ret, IdlePoll ret (view x)

theorem Vacant.advance (h : Vacant w e sig b k x)
    (path : Span e sig (ControlStep Registry.PC.Journal.kept w e sig) k x l c)
    (ctx : SlotModel.FaultDispatch.Context w e c) (keep : SlotModel.Kept x c)
    (fr : Frame IdleOutside x.cpu.external c.cpu.external) : Vacant w e sig b l c := by
  obtain ⟨cov,atC,_⟩ := path.traced h.actual h.covered
  have clean := path.map (Q := SlotModel.FaultDispatch.CleanupStep w e sig)
    fun _ _ _ _ _ hit => CleanupStep.trap hit.1.1
  refine ⟨h.boot,ctx,keep.root.trans h.cr3,h.root.idle fr,?_,
    CleanupStep.registration clean h.registered h.boot,cov,atC,
    h.edges.trans (clean.map fun _ _ _ _ _ hit => hit.run)⟩
  intro v
  unfold skipWord
  rw [stateWord.idle fr]
  exact h.empty v

theorem Vacant.visit (h : Vacant w e sig b k x) (poll : IdlePoll ret (view x)) :
    BootPair.VisitAt w e sig b (EmptyPoll w e sig b) k x :=
  .inr ⟨h.ctx.ready.core.priv,poll.pc,h,ret,poll⟩

end Kernel.Proofs.Direct.RunGuardCold
