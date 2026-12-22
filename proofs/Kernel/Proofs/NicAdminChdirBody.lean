import Kernel.Proofs.NicAdminChdirBodyExits

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (Regs entryAddr fieldAddr)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept TickOf EndAt EndAtCwd SegEnd)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open Kernel.Proofs.Direct.SlotModel.ProcessRun (ChdirCall ChdirBack chdirStoreRam)
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inoId inoRefs inoNlink)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a h c : PlatformState} {j k l l1 l2 n : Nat} {i : Fin 16} {ip : Addr} {x y : View}

theorem ofNat_toNat32 (v : BitVec 32) : v = BitVec.ofNat 32 v.toNat := by
  first
    | (rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]; done)
    | (apply BitVec.eq_of_toNat_eq
       rw [BitVec.toNat_ofNat]
       exact (Nat.mod_eq_of_lt v.isLt).symm)

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths
