import Kernel.Proofs.FlowCertCallStores
import Kernel.Proofs.FlowCertInvoke

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {x : View}

theorem setupAttributesGuard (pc : x.pc = 0x208e20) (sp : x.regs[4] = 0x123fe90)
    (bp : x.regs[5] = 0x123ffd0) : NicExec.GuardCert 13 x (AttributesCall (prepared x)) := by
  refine (setupAttributesZeroGuard pc bp).bind (m := 5) ?_
  rintro _ rfl
  refine NicExec.GuardCert.bind (n := 2) (m := 3) (patchAttributesGuard rfl bp) ?_
  rintro _ rfl
  exact callAttributesGuard rfl sp bp

def queuePayload (m : Ram) : Ram :=
  memStore (queueCommandRam m) 0x123fe48 0xffffffff00000007#64

def queueStack (m : Ram) : Ram :=
  memStore (queuePayload m) 0x123fde8 0x20a044#64

structure QueueCall (x y : View) : Prop where
  pc : y.pc = 0x209d70
  sp : y.regs[4] = 0x123fde8
  bp : y.regs[5] = 0x123fe80
  rdi : y.regs[7] = 0x123fe30
  rsi : y.regs[6] = 0x123fdf0
  dx : y.regs[2] = 0xb2d05e00
  cx : y.regs[1] = 0x17d78400
  regs : KeepsRegs [0,1,2,4,6,7] x.regs y.regs
  flags : y.flags = x.flags
  ram : y.ram = queueStack x.ram

theorem queueCallGuard (sp : x.regs[4] = 0x123fdf0) (bp : x.regs[5] = 0x123fe80) :
    NicExec.GuardCert 7 ⟨0x20a01c,x.regs,x.flags,queueCommandRam x.ram⟩ (QueueCall x) := by
  guard_flow_20a01c [sp,bp]
  apply NicExec.GuardCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,rfl,?_⟩
  · simp [sp]
  · simp [bp]
  · simp
  · simp
  · simp
  · simp
  · intro j hj keep
    simp at keep
    obtain ⟨n0,n1,n2,n4,n6,n7⟩ := keep
    simp [Ne.symm n0,Ne.symm n1,Ne.symm n2,Ne.symm n4,Ne.symm n6,Ne.symm n7]
  · simp [sp,queueStack,queuePayload]

theorem queueSetupGuard (pc : x.pc = 0x209fc3) (sp : x.regs[4] = 0x123fdf0)
    (bp : x.regs[5] = 0x123fe80) : NicExec.GuardCert 19 x (QueueCall x) := by
  refine (queueCommandGuard pc bp).bind (m := 7) ?_
  rintro _ rfl
  exact queueCallGuard sp bp

end Kernel.Proofs.Direct.FlowCert
