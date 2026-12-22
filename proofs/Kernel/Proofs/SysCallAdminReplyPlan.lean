import Kernel.Proofs.SysCallAdminReplyParts

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Admin
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Registry.PC.Avoid (OtherCert)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b c : PlatformState} {z : View} {h : Nat} {pc pc' : Addr}

structure Rep (w : InitialWorld) (e : PlatformEnv) (z : View) (pc : Addr) (b : PlatformState) :
    Prop where
  ready : HighCert.Ready w e b
  state : KernelState b
  ip : b.cpu.RIP = pc
  sp : (view b).regs[4] = 0x123fe00
  bp : (view b).regs[5] = 0x123fe40
  di : (view b).regs[7] = 0x1601000
  frame : Frame (fun p => Inputs p ∧ ¬ Window 0x123fde8 24 p ∧ ¬ Window 0x123fe50 64 p)
    z.ram b.cpu.external

end Kernel.Proofs.Direct.SlotModel.NetRun.Admin
