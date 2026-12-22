import Kernel.Proofs.FamilyVmMmapPageBody
import Kernel.Proofs.AssemblyRow
import Kernel.Proofs.AssemblyStrongTick

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtDispatchEntry IssuedCall)
open Kernel.Proofs.Direct.Assembly.Slice (CheckedTick StrongTick LaterUser UserResources RowWith
  StrongCosted AnswerStop)
open Kernel.Proofs.Direct.UserAlloc (BrkBounds)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {j n : Nat} {i : Fin 16} {ip : Addr}

def MmapPageFree (s : TraceStates) (j : Nat) : Prop :=
  regRsi (s j).cpu ≠ 0 ∧ (s j).cpu.GPR[10].setWidth 32 &&& 0x20#32 ≠ 0 ∧
    fixedOf (s j).cpu.GPR[10] = 0 ∧ ¬ (0x1fffff#64 : Addr).toNat < (regRsi (s j).cpu).toNat

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
