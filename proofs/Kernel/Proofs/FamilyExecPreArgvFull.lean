import Kernel.Proofs.FamilyExecPreSites
import Kernel.Proofs.SlotModelHistoryRule

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

slot_rule ProcessRun.ExecPre.ip201ab9

end Kernel.Proofs.Direct.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false
set_option linter.unusedSimpArgs false

theorem frame_load {m : Ram} {n : Nat} (a : Addr) (v : BitVec n) (b : Addr)
    (_lo : 0x210b10 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x211d60)
    (bl : 0x123fee8 ≤ b.toNat) (bu : b.toNat + 8 ≤ 0x123ff20) :
    memLoad (memStore m a v) b 64 = memLoad m b 64 :=
  memLoad_memStore_of_rangeApart m a b v 64
    (RangeApart.of_toNat (by omega) (by omega) (Or.inl (by omega)))

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
