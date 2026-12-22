import Harness.Proofs.ProcessTransportCursorLibrary
import Harness.Proofs.ServiceSecureFlow

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.TlsEntrySp
open _root_.Harness.Spec.ServiceSlot (pcAt)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open Kernel.Spec.Machine (stackPtr stackTop gpr)
open scoped JobChannel.Startup.Virtual

structure Call (r : KernelRun) (i : Nat) : Prop where
  room : Secure.globalEnd + 5168 ≤ (stackPtr (slotCpu r (i+1))).toNat
  top : (stackPtr (slotCpu r (i+1))).toNat + 8 ≤ 0x103ff0000
  push : ∃ src, (slotCpu r i).RIP = pcAt src ∧
    (stackPtr (slotCpu r (i+1))).toNat + 8 = (stackPtr (slotCpu r i)).toNat ∧
    stackTop (slotCpu r (i+1)) = pcAt (src + 5) ∧ src + 5 < 0x4c6e ∧
    ∀ g : BitVec 5, g.toNat < 16 → g ≠ 4 →
      gpr (slotCpu r (i+1)) g = gpr (slotCpu r i) g

end JobChannel.HTTPS.Agent.ServiceElf.Transport.TlsEntrySp
