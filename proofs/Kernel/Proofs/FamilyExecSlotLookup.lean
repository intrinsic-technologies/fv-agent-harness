import Kernel.Proofs.AssemblyExecLookupTail
import Kernel.Proofs.ProcessRunDriverReplay
import Kernel.Proofs.AssemblyDriverFramedRule

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.KernelObjects.Ramfs
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem LookupChecked.protectedGlobal {a : Addr} {n : Nat} {v : BitVec n}
    (lo : 0x210b10 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x211d60) :
    Direct.LoaderBoundary.Avoids SysTransition.Driver.Protected (Write.store a v).journal :=
  SysTransition.Driver.protectedStore (ExecPre.protectedGlobal lo hi) (by omega) (.inl (by omega))

slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.LookupChecked lookupRefusal
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.LookupChecked resolveFailed
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.LookupChecked resolveEpilogue
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.LookupChecked resolveNoEnt
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.LookupChecked resolveNotReg
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.LookupChecked toPermTest
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.LookupChecked resolveNoExec
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.LookupChecked resolveOk
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.LookupChecked afterResolveOk
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.LookupChecked lookupTail

theorem LookupFramed.protectedGlobal {a : Addr} {n : Nat} {v : BitVec n}
    (lo : 0x210b10 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x211d60) :
    Direct.LoaderBoundary.Avoids SysTransition.Driver.Framed.Protected (Write.store a v).journal :=
  SysTransition.Driver.Framed.protect (LookupChecked.protectedGlobal lo hi)
    (by omega) (.inl ⟨by omega,by omega⟩)

slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.LookupChecked
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.LookupFramed lookupRefusal
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.LookupChecked
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.LookupFramed resolveFailed
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.LookupChecked
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.LookupFramed resolveEpilogue
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.LookupChecked
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.LookupFramed resolveNoEnt
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.LookupChecked
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.LookupFramed resolveNotReg
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.LookupChecked
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.LookupFramed toPermTest
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.LookupChecked
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.LookupFramed resolveNoExec
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.LookupChecked
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.LookupFramed resolveOk
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.LookupChecked
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.LookupFramed afterResolveOk
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.LookupChecked
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.LookupFramed lookupTail

variable {rs : Direct.ProcessRun.Regs} {y : View} {i : Fin 16}

theorem lookupTailS (h : ResolveReturned rs y) (idx : LookupIndex y)
    (nb : y.regs[0] ≠ KernelObjects.Dispatch.kBlock)
    (caller : rs[7] = entryAddr i) (sf : SavedFrame rs y.ram) (key : inoMode y.ram 2 = 0x8100) :
    (∃ cost v, v ≠ KernelObjects.Dispatch.kBlock ∧ SysTransition.Driver.Framed.Safe.Proof cost y
      (fun out => AtRefusal rs v out ∧ out.ram = y.ram)) ∨
    (∃ n, n < 256 ∧ n ≠ 2 ∧ SysTransition.Driver.Framed.Safe.Proof 34 y
      (AtArgv rs (memStore y.ram 0x123fedc (BitVec.ofNat 32 n)))) :=
  LookupFramed.lookupTail h idx nb caller sf key

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
