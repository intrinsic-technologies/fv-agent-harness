import Kernel.Proofs.FlowCertCommand
import Kernel.Proofs.NicExecLive

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def prepared (x : View) : View := ⟨0x208e83,x.regs,x.flags,attributeRam x.ram⟩

structure AttributeEntry (w : InitialWorld) (e : PlatformEnv) (b c : PlatformState) : Prop where
  live : Live.Ready w e c
  pc : c.cpu.RIP = 0x2098a0
  sp : c.cpu.GPR[4] = 0x123fe88
  bp : c.cpu.GPR[5] = 0x123ffd0
  rdi : c.cpu.GPR[7] = 0x123ff18
  rsi : c.cpu.GPR[6] = 0x123fe98
  regs : KeepsRegs [4,6,7] b.cpu.GPR c.cpu.GPR
  flags : c.cpu.RFLAGS = b.cpu.RFLAGS
  cmd : Bytes c.cpu.external 0x123ff18 64 attributeByte
  ret : WordAt c.cpu.external 0x123fe88 0x208e96
  frame : Frame (fun p => Resume.StableByte w p ∧ attributeOutside p)
    b.cpu.external c.cpu.external

variable {w : InitialWorld} {e : PlatformEnv} {b c : PlatformState}
variable {y : View}

theorem attributeEntry (h : Live.Ready w e c) (done : AttributesCall (prepared (view b)) y)
    (hc : Matches y (view c)) (kept : Frame (Resume.StableByte w) y.ram c.cpu.external) :
    AttributeEntry w e b c := by
  have regs : c.cpu.GPR = y.regs := hc.regs
  have ram : y.ram = attributeStack b.cpu.external := done.ram
  rw [ram] at kept
  have mem : Frame Inputs (attributeStack b.cpu.external) c.cpu.external := by
    rw [← ram]
    exact hc.mem
  refine ⟨h,hc.pc.trans done.pc,by rw [regs]; exact done.sp,by rw [regs]; exact done.bp,
    by rw [regs]; exact done.rdi,by rw [regs]; exact done.rsi,
    by rw [regs]; exact done.regs,hc.flags.trans done.flags,?_,?_,?_⟩
  · apply (attributeStackBytes _).frame mem (by decide)
    intro p hp
    left
    unfold Workspace
    unfold Window at hp
    omega
  · apply (attributeReturn _).frame mem
    intro j hj
    left
    unfold Workspace
    rw [addr_sum _ _ (by simp; omega)]
    simp only [BitVec.reduceToNat]
    omega
  · exact fun p hp => (kept p hp.1).trans (attributeStackFrame _ p hp.2)

end Kernel.Proofs.Direct.FlowCert
