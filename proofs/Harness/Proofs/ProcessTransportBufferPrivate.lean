import Harness.Proofs.ProcessTransportBufferPrivateSpec
import Harness.Proofs.ProcessTransportBufferGuestUdec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Buffer.Certified
open ServiceElf.Transport

theorem protectedBufferGuest : ProtectedBufferGuest := by
  constructor
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h target args safe high ordinary
    obtain ⟨t,a,_,p⟩ := buf_put h target args safe
    exact ⟨t,a,p high ordinary⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h target space str low safe high ordinary
    obtain ⟨t,a,_,p⟩ := buf_str h target space str low safe
    exact ⟨t,a,p high ordinary⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h target space value bound room safe high ordinary
    obtain ⟨t,a,_,p⟩ := buf_udec h target space value bound room safe
    exact ⟨t,a,p high ordinary⟩

end JobChannel.HTTPS.Agent.ServiceElf.Buffer.Certified
