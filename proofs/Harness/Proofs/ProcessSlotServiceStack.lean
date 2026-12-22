import Harness.Proofs.ProcessTransportBioGuest
import Harness.Proofs.ServiceMainSupply

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceStack
open X86Proofs
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def PostingStack : Prop :=
  ∀ {root caller s : Slot.CPU} {key : Option Bytes} {loop : Main.Loop} {wire : Bytes},
    Code.Posting root caller s key loop wire →
    stackPtr root = 0x103feffb8 → stackPtr s = 0x103feff58

theorem posting : PostingStack := by
  intro root caller s key loop wire call saved
  calc
    stackPtr s = stackPtr s + 8 + 40 + 48 - 48 - 40 - 8 := by
      simp only [BitVec.add_sub_cancel]
    _ = (0x103feffb8 : BitVec 64) - 48 - 40 - 8 := by
      rw [call.call.sp, call.source.ctx.base.ptr, saved]
    _ = 0x103feff58 := by decide

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceStack
