import Kernel.Proofs.SysTransitionTarget

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (OutsideCall GuardBytes)
open Kernel.Proofs.Direct.Schedule (procTF_nat OutsideTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

def TxKeep (p : Addr) : Prop :=
  Inputs p ∧ OutsideCall 0 p ∧ ¬ Window 0x123ff00 24 p

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a d : PlatformState} {ip : Addr} {j k l : Nat} {p : Addr}

end Kernel.Proofs.Direct.SlotModel.NetRow
