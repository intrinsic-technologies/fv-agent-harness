import Kernel.Proofs.SysCallAdminCheck
import Kernel.Proofs.SysCallAdminReplyChain
import Kernel.Proofs.SysCallAdminPollStart

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Admin
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b : PlatformState} {z : View} {h : Nat} {r : Addr}

structure Returned (w : InitialWorld) (e : PlatformEnv) (r : Addr) (z : View)
    (c : PlatformState) : Prop where
  ready : HighCert.Ready w e c
  state : KernelState c
  ip : c.cpu.RIP = r
  sp : (view c).regs[4] = 0x123fe50
  bx : (view c).regs[3] = memLoad z.ram 0x123fe18 64
  r12 : (view c).regs[12] = memLoad z.ram 0x123fe20 64
  r13 : (view c).regs[13] = memLoad z.ram 0x123fe28 64
  r14 : (view c).regs[14] = memLoad z.ram 0x123fe30 64
  r15 : (view c).regs[15] = memLoad z.ram 0x123fe38 64
  bp : (view c).regs[5] = memLoad z.ram 0x123fe40 64
  frame : Frame (fun p => Inputs p ∧ ¬ PollArea p) z.ram c.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
theorem saveInside {a : Addr} (lo : 0x123fe18 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x123fe50) :
    Inside (fun p => Inputs p ∧ ¬ Window 0x123fde8 24 p ∧ ¬ Window 0x123fe50 64 p) a 8 :=
  ⟨by omega,by omega,fun p l u => ⟨(inputArea (n := 8) (by omega) (by omega)).2.2 p l u,
    fun w => by unfold Window at w; omega,fun w => by unfold Window at w; omega⟩⟩

end Kernel.Proofs.Direct.SlotModel.NetRun.Admin
