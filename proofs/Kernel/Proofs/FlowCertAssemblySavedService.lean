import Kernel.Proofs.FlowCertAssemblyPeerFrame
import Kernel.Proofs.AssemblySliceEnd

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {k l : Nat} {i : Fin 16} {o r : StepObs} {P : Invariant}

open SlotModel.SysTransition (PidVisit heldOther heldIret slotNum)
open SlotModel.Schedule (HeldBytes ParkedBytes Parked LoggedVisit ChangeBytes successor)
open ProcessRun (fieldAddr field_nat field_load lm)
variable {j n t : Nat} {v : Fin 16} {ip entry sp : Addr}

open SlotModel.SysTransition (CanResume)

structure SavedService (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (l : Nat) (y : PlatformState) : Prop where
  original : ∃ j pc k d, PidVisit w e sig b j 3 0 pc k d ∧ k ≤ l ∧
    Frame (HeldBytes 0) d.cpu.external y.cpu.external ∧ pc.toNat < 2^47 ∧
    ProcessRun.field (traceWith e sig b j) 0 lm.procPidOff = 1
  parked : Parked 0 1 1 y.cpu.external
  fx : FxState.ValidSlot y.cpu.external 0
  root : memLoad y.cpu.external (fieldAddr 0 728) 64 = c6iMetalLayout.slotPml4 0
  fs : memLoad y.cpu.external (fieldAddr 0 736) 64 = 0
  empty : ∀ v : Fin 16, 3 ≤ v.val → memLoad y.cpu.external (fieldAddr v 688) 32 = 0

end Kernel.Proofs.Direct.Assembly.Slice
