import Kernel.Proofs.NicExecQueuePlan
import Kernel.Proofs.FlowCertQueueStackReply
import Kernel.Proofs.NicAdminPollTest

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec.Queue
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open NicAdmin.Probe (Branch)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d : PlatformState} {n i : Nat} {x : View} {id : BitVec 16}
  {dest testPC : Addr} {cmd : ByteArray} {ret : Addr}

structure Advance (w : InitialWorld) (e : PlatformEnv) (dest : Addr)
    (b c : PlatformState) : Prop where
  ready : NicBar.Ready w e c
  pc : c.cpu.RIP = dest
  regs : KeepsRegs [0] b.cpu.GPR c.cpu.GPR
  frame : Frame (Resume.StableByte w) b.cpu.external c.cpu.external

theorem Advance.stack (out : Advance w e dest b c) (reply : FlowCert.CqStack id b.cpu.external) :
    FlowCert.CqStack id c.cpu.external := by
  apply reply.frame
  apply out.frame.mono
  intro p hp
  apply Inputs.stable out.ready.cpu.world
  left
  unfold Window at hp
  unfold Workspace
  omega

structure NextCall (w : InitialWorld) (e : PlatformEnv) (cmd : ByteArray) (ret : Addr)
    (b c : PlatformState) : Prop where
  called : ∃ a, Entry w e cmd ret a c
  regs : KeepsRegs [0,4,6,7] b.cpu.GPR c.cpu.GPR
  frame : Frame (fun p => Resume.StableByte w p ∧ Outside p) b.cpu.external c.cpu.external

theorem Advance.call (h : Advance w e dest b c) (entry : Entry w e cmd ret c d) :
    NextCall w e cmd ret b d :=
  ⟨⟨c,entry⟩,(h.regs.mono (by simp)).trans entry.regs,
    (h.frame.mono fun _ hp => hp.1).trans entry.frame⟩

end Kernel.Proofs.Direct.NicExec.Queue
