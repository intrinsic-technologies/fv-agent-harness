import Kernel.Proofs.FlowCertGuardMacros
import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def setupAttributesZeroRam (m : Ram) : Ram :=
  memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore m
    0x123ff18 0#64)
    0x123ff50 0#64)
    0x123ff48 0#64)
    0x123ff40 0#64)
    0x123ff38 0#64)
    0x123ff30 0#64)
    0x123ff28 0#64)
    0x123ff20 0#64

theorem setupAttributesZeroGuard {x : View} (pc : x.pc = 0x208e20) (bp : x.regs[5] = 0x123ffd0) :
    NicExec.GuardCert 8 x (fun y => y = ⟨0x208e75,x.regs,x.flags,setupAttributesZeroRam x.ram⟩) := by
  apply NicExec.GuardCert.atPc pc
  guard_flow_208e20 [bp]
  apply NicExec.GuardCert.done
  try simp only [bp]
  rfl

end Kernel.Proofs.Direct.FlowCert
