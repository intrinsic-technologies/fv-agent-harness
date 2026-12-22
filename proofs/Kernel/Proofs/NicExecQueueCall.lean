import Kernel.Proofs.NicExecQueueSites

namespace Kernel.Proofs.Direct.NicExec.Queue
open X86 X86.Helpers X86.Machine X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Call (ret : Addr) (x y : View) : Prop where
  pc : y.pc = 0x209f30
  sp : y.regs[4] = 0x123fe88
  bp : y.regs[5] = 0x123ffd0
  rdi : y.regs[7] = 0x123ff60
  rsi : y.regs[6] = 0x123fed8
  regs : KeepsRegs [4,6,7] x.regs y.regs
  flags : y.flags = x.flags
  ram : y.ram = memStore x.ram 0x123fe88 ret

theorem txCqCall {x : View} (pc : x.pc = 0x208f81) (sp : x.regs[4] = 0x123fe90)
    (bp : x.regs[5] = 0x123ffd0) : GuardCert 3 x (Call 0x208f91 x) := by
  apply GuardCert.atPc pc
  guard_flow_208f81 [sp,bp]
  apply GuardCert.done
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

theorem txSqCall {x : View} (pc : x.pc = 0x209018) (sp : x.regs[4] = 0x123fe90)
    (bp : x.regs[5] = 0x123ffd0) : GuardCert 3 x (Call 0x209028 x) := by
  apply GuardCert.atPc pc
  guard_flow_209018 [sp,bp]
  apply GuardCert.done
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

theorem rxCqCall {x : View} (pc : x.pc = 0x20908d) (sp : x.regs[4] = 0x123fe90)
    (bp : x.regs[5] = 0x123ffd0) : GuardCert 3 x (Call 0x20909d x) := by
  apply GuardCert.atPc pc
  guard_flow_20908d [sp,bp]
  apply GuardCert.done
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

theorem rxSqCall {x : View} (pc : x.pc = 0x209124) (sp : x.regs[4] = 0x123fe90)
    (bp : x.regs[5] = 0x123ffd0) : GuardCert 3 x (Call 0x209134 x) := by
  apply GuardCert.atPc pc
  guard_flow_209124 [sp,bp]
  apply GuardCert.done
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

end Kernel.Proofs.Direct.NicExec.Queue
