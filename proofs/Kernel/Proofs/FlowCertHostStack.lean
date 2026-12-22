import Kernel.Proofs.FlowCertHostSites
import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def hostCommandRam (m : Ram) : Ram :=
  memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore m
    0x123fe20 0#64)
    0x123fe58 0#64)
    0x123fe50 0#64)
    0x123fe48 0#64)
    0x123fe40 0#64)
    0x123fe38 0#64)
    0x123fe30 0#64)
    0x123fe28 0#64)
    0x123fe22 9#8)
    0x123fe31 0x1c#8)
    0x123fe34 0x1608000#32)
    0x123fe38 0#32

theorem hostCommand {x : View} (pc : x.pc = 0x20993e) (bp : x.regs[5] = 0x123fe80) :
    NicExec.GuardCert 12 x (fun y => y = ⟨0x209994,x.regs,x.flags,hostCommandRam x.ram⟩) := by
  apply NicExec.GuardCert.atPc pc
  guard_flow_20993e [bp]
  apply NicExec.GuardCert.done
  try simp only [bp]
  rfl

end Kernel.Proofs.Direct.FlowCert
