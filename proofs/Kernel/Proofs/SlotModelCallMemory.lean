import Kernel.Proofs.SlotModelAuthorized
import Kernel.Proofs.SysTransitionDelivery
import Kernel.Proofs.TrapLandingRequest
import Kernel.Proofs.UserRunAdvance

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c d : PlatformState} {i : Fin 16} {j k l n : Nat} {ip : Addr} {o : StepObs}

theorem UserRun.Issued.callMemory (h : UserRun.Issued w e sig b j c i n ip d)
    (step : UserRun.Transition w e sig b j c i d o)
    (atJ : RunSecurity.At I w e sig b j c) (src : UserRun.AtUser w sig j i c) :
    CallMemory e sig b j (j+1) d := by
  obtain ⟨cov,next,obs⟩ := step.edge.actual atJ.state atJ.covered
  obtain ⟨t,ret,eq⟩ := step.retirement
  have state : d = (complete e (raiseSignal (sig j) c) t).1 := congrArg Prod.fst eq
  have seen : o = (complete e (raiseSignal (sig j) c) t).2 := congrArg Prod.snd eq
  have before := atJ.state
  subst c
  refine ⟨cov,next,(src.ready.slot.image.slots 0).holds,?_,?_,?_,?_⟩
  · rw [state]
    exact UserRun.tables (ret.full_frame atJ) 0
  · rw [h.result]
    exact callSlot atJ.boot.1 src.conditions.precise e (sig j) n ip 0
  · intro u lo hi
    have : u = j := by omega
    subst u
    rw [obs,seen]
    unfold Tx.txDoorbellWrites
    rw [UserRun.mmio_empty atJ.boot.1 src.conditions.precise.ready.events ret.writes]
    rfl
  · intro old p hp
    apply NicBar.servicePresent ret.step step.edge
    rw [ret.writes.nic p (.inl hp)]
    exact old p hp

namespace SlotModel.SysTransition

omit [Kernel.Proofs.NetworkConfig] in
theorem CallMemory.passage (mem : CallMemory e sig b j k a)
    (path : Span e sig (TrapLanding.Debug.Passage e sig) k a l c) :
    CallMemory e sig b j l c :=
  TrapLanding.Debug.Passage.callMemory path mem

theorem AtDispatchEntry.memory (h : AtDispatchEntry w e sig b j i ip k c)
    (mem : CallMemory e sig b j (j+1) (traceWith e sig b (j+1))) :
    CallMemory e sig b j k c := mem.passage h.passage

end SlotModel.SysTransition
end Kernel.Proofs.Direct
