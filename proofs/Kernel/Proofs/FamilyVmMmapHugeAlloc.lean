import Kernel.Proofs.FamilyVmMmapHugeRows
import Kernel.Proofs.FamilyVmMmapSmallRow
import Kernel.Proofs.FamilyVmMmapHugeBody

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtDispatchEntry IssuedCall)
open Kernel.Proofs.Direct.Assembly.Slice (CheckedTick StrongTick LaterUser UserResources RowWith
  StrongCosted AnswerStop)
open Kernel.Proofs.Direct.UserAlloc (BrkBounds cursor2M)
open Kernel.Proofs.Direct.UserImage (hugePages)
open Kernel.Spec.PageTable (hugeBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {j n : Nat} {i : Fin 16} {ip : Addr}

def MmapHugeFits (i : Fin 16) (s : TraceStates) (j : Nat) : Prop :=
  MmapHighFixed s j ∧ regRdi (s j).cpu <<< 43 = 0 ∧
    ¬ (bump (hugeBytes i) + 0x200000000#64).toNat ≤ (regRdi (s j).cpu).toNat ∧
    ¬ (bump (hugeBytes i) + 0x200000000#64 - regRdi (s j).cpu).toNat < (regRsi (s j).cpu).toNat ∧
    ∃ a z : Nat, regRdi (s j).cpu = cursor2M a ∧
      Direct.UserAlloc.hugeUp (regRsi (s j).cpu) + regRdi (s j).cpu = cursor2M z ∧ a < z ∧
      z ≤ hugePages i

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
