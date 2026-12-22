import Harness.Proofs.ProcessTransportCursorWalk
import Harness.Proofs.ServiceElfUlib

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.DecoderScope
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs

abbrev Allowed (i : Nat) : Prop :=
  if i = 0x49b8 ∨ i = 0x1a82 ∨ i = 0x18cc then False else True

scoped instance (priority := high) zone : SiteScope where
  allowed := Allowed
  ack i h := by
    unfold AckSite at h
    unfold Allowed
    split
    · omega
    · trivial

def Away (pc : Word) : Prop :=
  pc ≠ pcAt 0x49b8 ∧ pc ≠ pcAt 0x1a82 ∧ pc ≠ pcAt 0x18cc

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] {s t u : X86.State σ} {c : Region}

theorem source (edge : CertStep (zone := zone) s t) : Away s.RIP := by
  obtain ⟨op,ip,_,_,_,lo,site,_⟩ := edge.checked
  have ok : Allowed op.off := site.allowed
  have addr : s.RIP.toNat = 0x100000000 + op.off := by
    rw [ip]
    change ((0x100000000 : BitVec 64) + BitVec.ofNat 64 op.off).toNat = _
    rw [BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat,
      show (0x100000000 : BitVec 64).toNat = 0x100000000 by rfl] <;> omega
  unfold Allowed at ok
  split at ok
  · contradiction
  refine ⟨?_,?_,?_⟩ <;> intro eq <;> rw [eq] at addr
  · change 0x1000049b8 = 0x100000000 + op.off at addr
    omega
  · change 0x100001a82 = 0x100000000 + op.off at addr
    omega
  · change 0x1000018cc = 0x100000000 + op.off at addr
    omega

private theorem inZone {src dst : SiteScope} {i len : Nat} {pre : X86.State σ → Prop}
    (site : SiteAt (zone := src) i len s pre) (ok : dst.allowed i) :
    SiteAt (zone := dst) i len s pre := by
  cases site
  constructor <;> assumption

theorem forgetStep (edge : CertStep (zone := zone) s t) : CertStep (zone := SiteScope.all) s t := by
  obtain ⟨op,ip,pin,pre,code,lo,site,safe⟩ := edge.checked
  exact CertStep.mk (zone := SiteScope.all) edge.next edge.ready
    ⟨op,ip,pin,pre,code,lo,inZone (dst := SiteScope.all) site True.intro,safe⟩

theorem forget (h : CertWalk (zone := zone) s t) : CertWalk (zone := SiteScope.all) s t := by
  induction h with
  | nil => exact CertWalk.nil (zone := SiteScope.all) _
  | cons edge _ ih => exact CertWalk.cons (zone := SiteScope.all) (forgetStep edge) ih

theorem narrow (edge : CertStep (zone := SiteScope.all) s t) (ok : Away s.RIP) :
    CertStep (zone := zone) s t := by
  rcases edge with ⟨next,ready,op,ip,pin,pre,code,lo,site,safe⟩
  refine ⟨next,ready,op,ip,pin,pre,code,lo,inZone (dst := zone) site ?_,safe⟩
  change Allowed op.off
  unfold Allowed
  split
  · rename_i bad
    rcases bad with eq | eq | eq
    · exact ok.1 (ip.trans (congrArg pcAt eq))
    · exact ok.2.1 (ip.trans (congrArg pcAt eq))
    · exact ok.2.2 (ip.trans (congrArg pcAt eq))
  · trivial

omit [MemoryModel σ] in
private theorem flatten (h : ToolsArgs.Flow c s t) (library : c.base ≠ ToolsArgs.stringCode.base) :
    Binary.LocalPath c s t := by
  induction h with
  | start p => exact p
  | join _ tail ih => exact ih.join tail
  | callee eq _ _ _ => exact False.elim (library (congrArg Region.base eq))

omit [PhysicalMemory σ] [Bindings] [Translate_Linear_To_Physical.Semantics σ]
    [Handle_Vectored_Event.Semantics σ] [MemoryModel σ] in
private theorem lowStep (inside : Binary.Member c s)
    (low : (pcAt c.base).toNat + c.bytes.length ≤ 0x1000018cc) : Away s.RIP := by
  have lt := Nat.lt_of_lt_of_le inside.2 low
  refine ⟨?_,?_,?_⟩ <;> intro eq <;> rw [eq] at lt <;> exact absurd lt (by decide)

theorem ofLocal (p : Binary.LocalPath c s t)
    (walk : CertWalk (zone := SiteScope.all) s t)
    (low : (pcAt c.base).toNat + c.bytes.length ≤ 0x1000018cc) :
    CertWalk (zone := zone) s t := by
  induction p with
  | nil => exact .nil _
  | cons member step _ ih =>
    cases walk with
    | nil => exact .nil _
    | cons edge rest =>
      cases CoreTransfer.deterministic step (CertStep.next (zone := SiteScope.all) edge)
      exact .cons (narrow edge (lowStep member low)) (ih rest)

theorem ofLow (path : ToolsArgs.Flow c s t)
    (walk : CertWalk (zone := SiteScope.all) s t)
    (low : (pcAt c.base).toNat + c.bytes.length ≤ 0x1000018cc := by decide)
    (library : c.base ≠ ToolsArgs.stringCode.base := by decide) :
    CertWalk (zone := zone) s t :=
  ofLocal (flatten path library) walk low

end JobChannel.HTTPS.Agent.ServiceElf.Transport.DecoderScope

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked

scoped instance (priority := high) decoderSites : Transport.SiteScope :=
  Transport.DecoderScope.zone

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
