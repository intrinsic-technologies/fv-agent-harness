import Harness.Proofs.ProcessScrubCleanWalk
import Harness.Proofs.ToolsStringPath

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ} {c : Region}

private theorem cleanLocalPrefix (p : Binary.LocalPath c s t)
    (miss : (pcAt 0x90).toNat < (pcAt c.base).toNat ∨
      (pcAt c.base).toNat + c.bytes.length ≤ (pcAt 0x90).toNat)
    (tail : CertWalk t u → CertWalk (zone := SiteScope.noFill) t u)
    (walk : CertWalk s u) : CertWalk (zone := SiteScope.noFill) s u := by
  induction p with
  | nil => exact tail walk
  | cons member step _ ih =>
    cases walk with
    | nil => exact CertWalk.nil (zone := SiteScope.noFill) _
    | cons cert rest =>
      cases CoreTransfer.deterministic step cert.next
      refine CertWalk.cons (zone := SiteScope.noFill) (CleanProtectedWalk.ofStep cert ?_) (ih tail rest)
      intro eq
      unfold Binary.Member at member
      rw [eq] at member
      omega

private theorem cleanFlowPrefix (p : ToolsArgs.Flow c s t)
    (miss : (pcAt 0x90).toNat < (pcAt c.base).toNat ∨
      (pcAt c.base).toNat + c.bytes.length ≤ (pcAt 0x90).toNat)
    (tail : CertWalk t u → CertWalk (zone := SiteScope.noFill) t u)
    (walk : CertWalk s u) : CertWalk (zone := SiteScope.noFill) s u := by
  induction p with
  | start path => exact cleanLocalPrefix path miss tail walk
  | join _ path ih => exact ih (cleanLocalPrefix path miss tail)
  | callee _ _ path ih => exact ih (cleanLocalPrefix path (by decide) tail)

theorem CertWalk.ofReturn {m : σ} {r : Word}
    (walk : CertWalk s t) (ret : ToolsArgs.Returned c s t m r)
    (miss : (pcAt 0x90).toNat < (pcAt c.base).toNat ∨
      (pcAt c.base).toNat + c.bytes.length ≤ (pcAt 0x90).toNat := by decide) :
    CertWalk (zone := SiteScope.noFill) s t :=
  cleanFlowPrefix ret.path miss (fun _ => CertWalk.nil (zone := SiteScope.noFill) _) walk

theorem CleanProtectedWalk.ofReturn {m : σ} {r : Word}
    (walk : ProtectedWalk s t) (ret : ToolsArgs.Returned c s t m r)
    (miss : (pcAt 0x90).toNat < (pcAt c.base).toNat ∨
      (pcAt c.base).toNat + c.bytes.length ≤ (pcAt 0x90).toNat := by decide) :
    CleanProtectedWalk s t :=
  CleanProtectedWalk.ofGuarded walk (CertWalk.ofReturn walk.walk ret miss)

end JobChannel.HTTPS.Agent.ServiceElf.Transport
