import Kernel.Proofs.FamilyExecPreVectorData
import Kernel.Proofs.ProcessRunDriverReplay
import Kernel.Proofs.AssemblyDriverFramedRule

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Direct.LoaderBoundary (Avoids)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 800000

theorem EnvChecked.protectedGlobal {a : Addr} {n : Nat} {v : BitVec n}
    (lo : 0x210b10 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x211d60) :
    Avoids SysTransition.Driver.Protected (Write.store a v).journal :=
  SysTransition.Driver.protectedStore (ExecPre.protectedGlobal lo hi) (by omega) (.inl (by omega))

theorem EnvFramed.protectedGlobal {a : Addr} {n : Nat} {v : BitVec n}
    (lo : 0x210b10 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x211d60) :
    Avoids SysTransition.Driver.Framed.Protected (Write.store a v).journal :=
  SysTransition.Driver.Framed.protect (EnvChecked.protectedGlobal lo hi) (by omega)
    (.inl ⟨by omega,by omega⟩)

slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.EnvChecked envpNull
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.EnvChecked envpStart
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.EnvChecked envLoopCall
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.EnvChecked envPtrEnd
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.EnvChecked envPtrStrCall
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.EnvChecked envPtrFaultK
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.EnvChecked envTooManyK
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.EnvChecked envStrFaultK
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.EnvChecked envStrFullK
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.EnvChecked envStrNextData

slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.EnvChecked
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.EnvFramed envpNull
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.EnvChecked
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.EnvFramed envpStart
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.EnvChecked
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.EnvFramed envLoopCall
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.EnvChecked
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.EnvFramed envPtrEnd
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.EnvChecked
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.EnvFramed envPtrStrCall
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.EnvChecked
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.EnvFramed envPtrFaultK
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.EnvChecked
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.EnvFramed envTooManyK
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.EnvChecked
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.EnvFramed envStrFaultK
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.EnvChecked
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.EnvFramed envStrFullK
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.EnvChecked
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.EnvFramed envStrNextData

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
