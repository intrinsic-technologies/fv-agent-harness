import Kernel.Proofs.FlowCertGuardMacros
import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def patchAttributesRam (m : Ram) : Ram :=
  memStore (memStore m
    0x123ff1a 8#8)
    0x123ff29 1#8

theorem patchAttributesGuard {x : View} (pc : x.pc = 0x208e75) (bp : x.regs[5] = 0x123ffd0) :
    NicExec.GuardCert 2 x (fun y => y = ⟨0x208e83,x.regs,x.flags,patchAttributesRam x.ram⟩) := by
  apply NicExec.GuardCert.atPc pc
  guard_flow_208e75 [bp]
  apply NicExec.GuardCert.done
  try simp only [bp]
  rfl

def queueCommandRam (m : Ram) : Ram :=
  memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore m
    0x123fe30 0#64)
    0x123fe68 0#64)
    0x123fe60 0#64)
    0x123fe58 0#64)
    0x123fe50 0#64)
    0x123fe48 0#64)
    0x123fe40 0#64)
    0x123fe38 0#64)
    0x123fe32 0x409#16)
    0x123fe41 0xc#8)
    0x123fe34 0x200#32)
    0x123fe38 0x1609000#64

theorem queueCommandGuard {x : View} (pc : x.pc = 0x209fc3) (bp : x.regs[5] = 0x123fe80) :
    NicExec.GuardCert 12 x (fun y => y = ⟨0x20a01c,x.regs,x.flags,queueCommandRam x.ram⟩) := by
  apply NicExec.GuardCert.atPc pc
  guard_flow_209fc3 [bp]
  apply NicExec.GuardCert.done
  try simp only [bp]
  rfl

end Kernel.Proofs.Direct.FlowCert
