import Kernel.Proofs.FamilyVmGrowAnswer
import Kernel.Proofs.FamilyVmBrkRow
import Kernel.Proofs.AssemblyStrongTick

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtDispatchEntry IssuedCall)
open Kernel.Proofs.Direct.Assembly.Slice (CheckedTick StrongTick LaterUser UserResources)
open Kernel.Proofs.Direct.UserAlloc (BrkBounds brkStart brkCur pageUp)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {j n : Nat} {i : Fin 16} {ip : Addr}

def BrkGrows (i : Fin 16) (s : TraceStates) (j : Nat) : Prop :=
  ((brkStart (s j).cpu.external i).toNat ≤ (regRdi (s j).cpu).toNat ∧
      (regRdi (s j).cpu).toNat ≤ 0x102000000) ∧
    (pageUp (brkCur (s j).cpu.external i)).toNat < (pageUp (regRdi (s j).cpu)).toNat

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
