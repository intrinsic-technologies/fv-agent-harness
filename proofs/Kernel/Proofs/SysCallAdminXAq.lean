import Kernel.Proofs.RunServiceSlotIdle
import Kernel.Proofs.SysCallAdminXTrack
import Kernel.Proofs.FamilyVmMapLoggedVm
import Kernel.Proofs.HighCopyIngressNetRxAnswerTick
import Kernel.Proofs.SysCallAdminAq

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NicAdmin.Submit (entryAdd entryOpcode header)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {x : View} {h : Nat}
  {a : Addr} {op : BitVec 8}

macro "xtrack_step " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine HighCert.DTrackL.issue $site ?_ ?_ (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [$facts,*]; done)
   all_goals try direct_regs [Direct.Form.read8,Direct.Form.imm32,Direct.Form.nop,
     Direct.Form.load32,Direct.Form.compare8,Direct.Form.jcc,shortReg,$facts,*]))

end Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X
