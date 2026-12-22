import Harness.Spec.Headline.Conversation
import Harness.Spec.Service.Observable
import Harness.Proofs.FamilyChoice

set_option autoImplicit false

namespace Harness.Proofs.ProcessServiceCompare

open Harness.Spec.Headline JobChannel.HTTPS.Agent
open JobChannel.Controller (Edition)

def RepliesAtCuts : Prop :=
  ∀ (r s : KernelRun) (ed : Edition), PinnedRun r ed → PinnedRun s ed →
    SameExceptLoginKey r s →
    ∀ t u, r.Covered t → s.Covered u →
    TlsLibraryContractAt r t → TlsLibraryContractAt s u →
      let k := userStart r t
      let j := userStart s u
      (ServiceElf.Main.bootKey r k).map List.length =
        (ServiceElf.Main.bootKey s j).map List.length →
      SameProviderReplies r k (t - k) s j (u - j) →
      RepliesAgree r k (t - k) s j (u - j)

end Harness.Proofs.ProcessServiceCompare
