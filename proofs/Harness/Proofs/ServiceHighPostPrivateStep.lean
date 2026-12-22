import Harness.Proofs.HighMainCertPath
import Harness.Proofs.ProcessScrubWrite
import Harness.Proofs.ServiceHttpStack
import Harness.Proofs.ServiceSecureContract

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPost.Private
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    {s u v : X86.State σ} {j lo hi : Nat}

omit [Bindings] trans event [MemoryModel σ] in
theorem target (ip : u.RIP = pcAt j) (safe : ProtectedOffset j := by decide) :
    ProtectedTarget u := by
  unfold ProtectedTarget
  rw [ip]
  exact ⟨safe.1,safe.2.1,fun bad => (safe.2.2 bad).elim⟩

variable [zone : SiteScope]

theorem unchanged (cert : CertStep s u) (mem : u.external = s.external)
    (ip : u.RIP = pcAt j) (safe : ProtectedOffset j := by decide) : ProtectedWalk s u :=
  .one cert (.still mem) (target ip safe)

variable [DataModel σ]

theorem localWrite (cert : CertStep s u) (mem : Binary.Change s u lo hi)
    (above : Secure.globalEnd ≤ lo) (ip : u.RIP = pcAt j)
    (safe : ProtectedOffset j := by decide) : ProtectedWalk s u :=
  .one cert (.stack mem above) (target ip safe)

theorem call [Separate σ] {w : Word} (cert : CertStep u v) (push : Pushed u v j w)
    (sp : gpr u 4 = gpr s 4) (space : Secure.globalEnd + 64 ≤ (stackPtr s).toNat)
    (safe : ProtectedOffset j := by decide) : ProtectedWalk u v := by
  have dist : (pushAddr u).toNat + 8 = (stackPtr s).toNat := by
    have ptr : stackPtr u = stackPtr s := sp
    rw [pushAddr,ptr,BitVec.toNat_sub_of_le (by change 8 ≤ (stackPtr s).toNat; omega)]
    change (stackPtr s).toNat - 8 + 8 = _
    omega
  have size := (stackPtr s).isLt
  have ch := Binary.store push.mem (by change (pushAddr u).toNat + 8 ≤ 2^64; omega)
  exact localWrite cert ch (by omega) push.rip safe

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPost.Private
