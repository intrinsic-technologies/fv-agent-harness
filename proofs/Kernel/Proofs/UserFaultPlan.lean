import Kernel.Proofs.UserFaultOwner
import Kernel.Proofs.SlotModelTrapPlan
import Kernel.Proofs.UserFaultContext

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ProcessRun (lm)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false
set_option pp.maxSteps 320

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {i : Fin 16} {j : Fin 32} {a b c d : PlatformState} {x y : View}

theorem Context.stack_eq (h : Context w e b) (caches : Trap.Caches b c) :
    c.cpu.SS = b.cpu.SS := by
  rcases h.ss with kernel | ⟨old,null⟩
  · exact (caches.ss kernel).trans kernel.symm
  · exact (caches.null old null).trans null.symm

structure ExitReached (w : InitialWorld) (e : PlatformEnv) (i : Fin 16) (j : Fin 32)
    (b c : PlatformState) : Prop where
  context : Context w e c
  owner : Owner i c
  run : AtExit i j (view b) (view c)
  kept : Kept b c
  data : DataKept b c
  ss : c.cpu.SS = b.cpu.SS

structure SchedulerReached (w : InitialWorld) (e : PlatformEnv) (b c : PlatformState) : Prop where
  context : Context w e c
  root : c.cpu.CR3 = c6iMetalLayout.kernelPml4
  run : AtSchedule (view b) (view c)
  current : ramReadU32 c.cpu.external lm.currentSlotAddr = ramReadU32 b.cpu.external lm.currentSlotAddr
  kept : Kept b c
  data : DataKept b c
  ss : c.cpu.SS = b.cpu.SS

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
