import Kernel.Proofs.VisitTxSendJoin

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i j k : Nat} {ip : Addr}

theorem Dispatch.failedTables (d : Dispatch w e sig b j ip i a)
    (cut : FailedCut w e sig b j a k c) : NicBar.Tables c.cpu.external c.cpu.CR3 :=
  (NicBar.Tables.ofImage d.selected.image d.selected.ready.core.mapping).kept cut.kept

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
