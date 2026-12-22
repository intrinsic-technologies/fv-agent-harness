import Kernel.Proofs.FamilyExecPreSites
import Kernel.Proofs.SlotModelHistoryRule

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

slot_rule ProcessRun.ExecPre.ip201a6d
slot_rule ProcessRun.ExecPre.ip201a70
slot_rule ProcessRun.ExecPre.ip201a9b
slot_rule ProcessRun.ExecPre.ip201a9d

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

theorem test_js (af : Bool) (v : Addr) : condHolds 8 (testSpec af v v) = v.msb := by
  change (v &&& v).msb = v.msb
  rw [BitVec.and_self]

theorem test_js4 (af : Bool) (v : Addr) : condHolds 8#4 (testSpec af v v) = v.msb :=
  test_js af v

structure StrReturned (rs : Direct.ProcessRun.Regs) (k : Nat) (z : View) : Prop where
  pc : z.pc = 0x201a6d
  sp : z.regs[4] = 0x123fea0
  bp : z.regs[5] = 0x123ff10
  bx : z.regs[3] = rs[7]
  argv : z.regs[12] = rs[2]
  index : z.regs[14] = BitVec.ofNat 64 (8*k)
  envpWord : memLoad z.ram 0x123fee0 64 = rs[1]

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
