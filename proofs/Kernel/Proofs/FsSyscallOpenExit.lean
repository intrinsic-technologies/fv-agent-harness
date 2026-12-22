import Kernel.Proofs.NetRunPidRule
import Kernel.Proofs.ProcessRunKillEarly

namespace Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (sameMx)
open Kernel.Proofs.Direct.NetRun.Pid (stamp)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x : View} {r : Direct.ProcessRun.Regs}

theorem openBranch (af : Bool) (v : Addr) :
    (if condHolds 5 (testSpec af v v) then (0x203efe : Addr) else 0x203cb8) =
      if v = 0 then 0x203cb8 else 0x203efe := by
  have test : condHolds 5 (testSpec af v v) = !(v == 0) := ProcessKill.test_nz af v
  simp only [test,Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,ite_not]

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
