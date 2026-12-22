import Kernel.Proofs.FlowCertStack

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

structure AttributesCall (x y : View) : Prop where
  pc : y.pc = 0x2098a0
  sp : y.regs[4] = 0x123fe88
  bp : y.regs[5] = 0x123ffd0
  rdi : y.regs[7] = 0x123ff18
  rsi : y.regs[6] = 0x123fe98
  regs : KeepsRegs [4,6,7] x.regs y.regs
  flags : y.flags = x.flags
  ram : y.ram = memStore x.ram 0x123fe88 0x208e96#64

theorem callAttributesGuard {x : View} (pc : x.pc = 0x208e83) (sp : x.regs[4] = 0x123fe90)
    (bp : x.regs[5] = 0x123ffd0) : NicExec.GuardCert 3 x (AttributesCall x) := by
  apply NicExec.GuardCert.atPc pc
  guard_flow_208e83 [sp,bp]
  apply NicExec.GuardCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,rfl,?_⟩
  · simp [sp]
  · simp [bp]
  · simp
  · simp
  · intro j hj free
    simp at free
    obtain ⟨a,b,c⟩ := free
    simp [Ne.symm a,Ne.symm b,Ne.symm c]
  · simp [sp]

theorem setupAttributesZeroFrame (m : Ram) :
    Frame (fun p => ¬ Window 0x123ff18 64 p) m (setupAttributesZeroRam m) := by
  unfold setupAttributesZeroRam
  direct_frame []

end Kernel.Proofs.Direct.FlowCert
