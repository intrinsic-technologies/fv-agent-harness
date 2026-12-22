import Kernel.Proofs.FamilyExecPreVectorData
import Kernel.Proofs.ProcessRunDriverReplay
import Kernel.Proofs.AssemblyDriverFramedRule
import Kernel.Proofs.FamilyExecPreArgvReload

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Direct.LoaderBoundary (Avoids)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 400000

theorem ArgvChecked.protectedGlobal {a : Addr} {n : Nat} {v : BitVec n}
    (lo : 0x210b10 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x211d60) :
    Avoids SysTransition.Driver.Protected (Write.store a v).journal :=
  SysTransition.Driver.protectedStore (a := a) (v := v)
    (ExecPre.protectedGlobal (v := v) lo hi) (by omega) (.inl (by omega))

theorem ArgvFramed.protectedGlobal {a : Addr} {n : Nat} {v : BitVec n}
    (lo : 0x210b10 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x211d60) :
    Avoids SysTransition.Driver.Framed.Protected (Write.store a v).journal :=
  SysTransition.Driver.Framed.protect (a := a) (v := v)
    (ArgvChecked.protectedGlobal (v := v) lo hi) (by omega) (.inl (by omega))

slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.ArgvChecked argvNull
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.ArgvChecked
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.ArgvFramed argvNull

slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.ArgvChecked argvStartR
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.ArgvChecked
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.ArgvFramed argvStartR

slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.ArgvChecked loopCallR
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.ArgvChecked
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.ArgvFramed loopCallR

slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.ArgvChecked ptrEnd
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.ArgvChecked
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.ArgvFramed ptrEnd

slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.ArgvChecked ptrStrCall
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.ArgvChecked
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.ArgvFramed ptrStrCall

slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.ArgvChecked ptrFaultK
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.ArgvChecked
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.ArgvFramed ptrFaultK

slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.ArgvChecked ptrTooManyK
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.ArgvChecked
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.ArgvFramed ptrTooManyK

slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.ArgvChecked strFaultK
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.ArgvChecked
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.ArgvFramed strFaultK

slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.ArgvChecked strFullK
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.ArgvChecked
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.ArgvFramed strFullK

slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.ArgvChecked strNextData
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.ArgvChecked
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.ArgvFramed strNextData

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
