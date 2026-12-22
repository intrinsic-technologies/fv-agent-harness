import Kernel.Proofs.FamilyVmMmapEarlyRows
import Kernel.Proofs.FamilyVmMmapSmallBody
import Kernel.Proofs.FamilyVmGrowRow
import Kernel.Proofs.FamilyVmMapLoggedVm

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtDispatchEntry IssuedCall)
open Kernel.Proofs.Direct.Assembly.Slice (CheckedTick StrongTick LaterUser UserResources RowWith
  StrongCosted AnswerStop)
open Kernel.Proofs.Direct.UserAlloc (BrkBounds cursor4K)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {j n : Nat} {i : Fin 16} {ip : Addr}

def MmapFixedFits (s : TraceStates) (j : Nat) : Prop :=
  MmapFixedLow s j ∧ regRdi (s j).cpu <<< 52 = 0 ∧
    ¬ (0xfffffffefc110000#64 + regRdi (s j).cpu).toNat < (0xfffffffffe110000#64 : Addr).toNat ∧
    ¬ (0x102000000#64 - regRdi (s j).cpu + 0x1ef0000#64).toNat < (regRsi (s j).cpu).toNat ∧
    ∃ a z : Nat, regRdi (s j).cpu = cursor4K a ∧
      Direct.UserAlloc.pageUp (regRsi (s j).cpu) + regRdi (s j).cpu = cursor4K z ∧ a < z ∧ z ≤ 16384

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
