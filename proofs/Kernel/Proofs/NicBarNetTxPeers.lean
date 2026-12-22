import Kernel.Proofs.NicBarNetTxFrames

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (OutsideCall GuardBytes)
open Kernel.Proofs.Direct.Schedule (procTF_nat OutsideTF)
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat field_workspace)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a d : PlatformState} {ip : Addr} {j k l : Nat} {p : Addr} {v : Fin 16}

theorem tf0 : (Direct.Schedule.procTF 0).toNat = 0x20d410 := by simpa using procTF_nat 0

theorem txKeep_low (inp : Inputs p) (out : OutsideCall 0 p) (low : p.toNat < 0x123ff00) :
    TxKeep p := ⟨inp,out,by unfold Window; omega⟩

end Kernel.Proofs.Direct.SlotModel.NetRow
