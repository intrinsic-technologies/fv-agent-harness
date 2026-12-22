import Kernel.Proofs.FamilyExecPreEnvpPtr
import Kernel.Proofs.FamilyExecPreArgvFull

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

slot_rule ProcessRun.ExecPre.ip201b7d
slot_rule ProcessRun.ExecPre.ip201b80
slot_rule ProcessRun.ExecPre.ip201b82
slot_rule ProcessRun.ExecPre.ip201b89
slot_rule ProcessRun.ExecPre.ip201b8c
slot_rule ProcessRun.ExecPre.ip201b94
slot_rule ProcessRun.ExecPre.ip201b97
slot_rule ProcessRun.ExecPre.ip201b9a
slot_rule ProcessRun.ExecPre.ip201ba1
slot_rule ProcessRun.ExecPre.ip201ba7
slot_rule ProcessRun.ExecPre.ip201ba9
slot_rule ProcessRun.ExecPre.ip201bab
slot_rule ProcessRun.ExecPre.ip201bad
slot_rule ProcessRun.ExecPre.ip201bb8
slot_rule ProcessRun.ExecPre.ip201bbc
slot_rule ProcessRun.ExecPre.ip201bc3
slot_rule ProcessRun.ExecPre.ip201bc9
slot_rule ProcessRun.ExecPre.ip201bd0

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

theorem stack_load {m : Ram} {n : Nat} (a : Addr) (v : BitVec n) (b : Addr)
    (hi : a.toNat + n/8 ≤ 0x211d60) (bl : 0x211d60 ≤ b.toNat) (bu : b.toNat + 8 ≤ 2^64) :
    memLoad (memStore m a v) b 64 = memLoad m b 64 :=
  memLoad_memStore_of_rangeApart m a b v 64
    (RangeApart.of_toNat (by omega) (by omega) (Or.inl (by omega)))

structure EnvStrReturned (rs : Direct.ProcessRun.Regs) (k : Nat) (z : View) : Prop where
  pc : z.pc = 0x201b7d
  sp : z.regs[4] = 0x123fea0
  bp : z.regs[5] = 0x123ff10
  bx : z.regs[3] = rs[7]
  slot : z.regs[12] = 0x123fec0
  index : z.regs[14] = BitVec.ofNat 64 (8*k)
  envpWord : memLoad z.ram 0x123fee0 64 = rs[1]

structure EnvStrCounted (rs : Direct.ProcessRun.Regs) (k : Nat) (z : View) : Prop
    extends EnvStrReturned rs k z where
  count : z.regs[13] = (vecCount z.ram).setWidth 64

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
