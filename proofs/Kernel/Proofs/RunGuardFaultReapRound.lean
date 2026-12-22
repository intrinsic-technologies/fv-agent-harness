import Kernel.Proofs.RunGuardFaultRestore
import Kernel.Proofs.AssemblyStrongTick
import Kernel.Proofs.ScheduleRunParkProgress
import Kernel.Proofs.RunGuardFaultRejectTyped

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (StrongTick)
open SlotModel.FaultDispatch (Context IdleControl idle_scan cleanupCost)
open SlotModel.ProcessRun (releaseCost)
open SlotModel.Schedule (AtPop ScanReturn slot_low OutsideScan scanFirst roundCost Tried)
open SlotModel.SysTransition (slotNum)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

def ReapTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b g : PlatformState) (i : Fin 16) : Check := fun k a c o =>
  TrapReleaseStep w e sig b g i k a c o ∨ TrapReturnStep w e sig k a c o

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x f g d c y : PlatformState} {i v : Fin 16} {ret : Addr} {l m q k : Nat} {o : StepObs}

theorem ReapTick.strong (hit : ReapTick w e sig b g i k c y o) :
    StrongTick w e sig b k c y o :=
  hit.elim (fun a => a.edges) (fun a => a.edges (b := b))

def ReapRound (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (x : PlatformState) (i : Fin 16) (m : Nat) (g : PlatformState) : Resume.Post :=
  fun k c => ∃ q d, TrapReaped w e sig i m g q d ∧
    Span e sig (IdleControl w e sig) q d k c ∧ q + (20 + roundCost 0 d.cpu.external 16 0) ≤ k ∧
    Context w e c ∧ SlotModel.Kept d c ∧ SlotModel.DataKept d c ∧ SlotModel.Trap.Caches d c ∧
    Frame OutsideScan d.cpu.external c.cpu.external ∧ alive c < alive x ∧
    Tried false 0 0 0x2071d0 (view c)

end Kernel.Proofs.Direct.RunGuardCold
