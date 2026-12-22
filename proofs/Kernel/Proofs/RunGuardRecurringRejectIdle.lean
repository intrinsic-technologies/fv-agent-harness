import Kernel.Proofs.RunGuardRecurringRejectDecision
import Kernel.Proofs.ScheduleRunIdleTry
import Kernel.Proofs.AssemblySliceCostInvalid
import Kernel.Proofs.RunGuardCost
import Kernel.Proofs.AssemblySliceEmptyPoll

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (CheckedTick Costed)
open BootPair (VisitAt)
open Schedule (Logged)
open SlotModel (KernelChecked KernelState)
open SlotModel.Schedule (IdlePoll ScanReturn ScanFrame IdleFrame IdleOutside skipWord stateWord
  scanFirst roundCost)
open SlotModel.SysTransition (RestoreRoot)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 330000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x c : PlatformState} {k l : Nat}

structure KernelVacant (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (x : PlatformState) : Prop where
  boot : Booted pin w e b
  ready : SlotModel.Ready w e x
  kernel : KernelState x
  cr3 : x.cpu.CR3 = c6iMetalLayout.kernelPml4
  root : RestoreRoot x.cpu.external none
  empty : ∀ v, skipWord x.cpu.external v
  registered : RunService.Registration e sig b k x
  covered : CoveredPrefix e sig b k
  actual : traceWith e sig b k = x
  edges : Span e sig (RunEdge w e sig) 0 b k x

def RejectedPoll (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) :
    Resume.Post := fun k x => KernelVacant w e sig b k x ∧ IdlePoll 0x2071d0 (view x)

theorem KernelVacant.advance (h : KernelVacant w e sig b k x)
    (path : Span e sig (Logged e sig (KernelChecked w e sig)) k x l c)
    (ready : SlotModel.Ready w e c) (kernel : KernelState c) (kept : SlotModel.Kept x c)
    (fr : Frame IdleOutside x.cpu.external c.cpu.external) : KernelVacant w e sig b l c := by
  have log := Logged.span path
  obtain ⟨cov,atC,_⟩ := log.traced h.actual h.covered
  refine ⟨h.boot,ready,kernel,kept.root.trans h.cr3,h.root.idle fr,?_,
    h.registered.kernel h.boot log,cov,atC,h.edges.trans (log.map fun _ _ _ _ _ step => step.run)⟩
  intro v
  unfold skipWord
  rw [stateWord.idle fr]
  exact h.empty v

theorem RejectedPoll.visit (h : RejectedPoll w e sig b k x) :
    VisitAt w e sig b (RejectedPoll w e sig b) k x :=
  .inr ⟨h.1.ready.core.priv,h.2.pc,h⟩

end Kernel.Proofs.Direct.RunGuardCold
