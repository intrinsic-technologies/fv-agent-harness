import Harness.Proofs.LibFieldsSpec

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.LibFields
open Kernel.Spec.Machine (memLoad)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open scoped JobChannel.Startup.Virtual

def StreamBefore (r : KernelRun) (k t : Nat) : Prop :=
  ∀ {a b}, Interval r k a b → b ≤ t → ∀ off, off ∈ Object.stream.tracked →
    Quiet r a b .stream off →
      memLoad (slotCpu r b).external (Object.stream.addr off) 64 =
        memLoad (slotCpu r a).external (Object.stream.addr off) 64

end JobChannel.HTTPS.Agent.ServiceElf.Transport.LibFields
