import Harness.Proofs.ProcessTransportColdScope

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

open JobChannel.Startup
open X86 X86.Machine X86.Helpers X86Proofs

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] {s t u : X86.State σ}

theorem BeforePage.step (h : CertStep (zone := SiteScope.beforePage) s t) :
    CertStep s t := by
  letI := SiteScope.beforePage
  obtain ⟨op,ip,pin,pre,code,low,site,safe⟩ := h.checked
  exact CertStep.mk (zone := SiteScope.all) h.next h.ready
    ⟨op,ip,pin,pre,code,low,SiteAt.mk (zone := SiteScope.all)
      site.size site.positive site.valid site.region True.intro site.notPost,safe⟩

theorem BeforePage.miss (h : CertStep (zone := SiteScope.beforePage) s t) :
    s.RIP ≠ pcAt 0x49b8 := by
  letI := SiteScope.beforePage
  obtain ⟨op,ip,_,_,_,low,site,_⟩ := h.checked
  have permitted := site.allowed
  change (if op.off = 0x49b8 then False else True) at permitted
  intro eq
  have addr : (pcAt op.off).toNat = 0x100000000 + op.off := by
    change ((0x100000000 : BitVec 64) + BitVec.ofNat 64 op.off).toNat = _
    rw [BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat,
      show (0x100000000 : BitVec 64).toNat = 0x100000000 by rfl] <;> omega
  rw [← ip,eq] at addr
  change 0x1000049b8 = 0x100000000 + op.off at addr
  rw [ite_eq_left (by omega)] at permitted
  exact permitted

theorem BeforePage.ofStep (h : CertStep s t) (miss : s.RIP ≠ pcAt 0x49b8) :
    BeforePage s t := by
  obtain ⟨op,ip,pin,pre,code,low,site,safe⟩ := h.checked
  have ne : op.off ≠ 0x49b8 := fun eq => miss (ip.trans (congrArg pcAt eq))
  refine CertWalk.one (zone := SiteScope.beforePage)
    (CertStep.mk (zone := SiteScope.beforePage) h.next h.ready
      ⟨op,ip,pin,pre,code,low,SiteAt.mk (zone := SiteScope.beforePage)
        site.size site.positive site.valid site.region ?_ site.notPost,safe⟩)
  change if op.off = 0x49b8 then False else True
  rw [ite_eq_right ne]
  trivial

theorem BeforePage.join (h : BeforePage s t) (k : BeforePage t u) : BeforePage s u :=
  CertWalk.join (zone := SiteScope.beforePage) h k

theorem BeforePage.forget (h : BeforePage s t) : CertWalk s t := by
  change CertWalk (zone := SiteScope.beforePage) s t at h
  induction h with
  | nil => exact .nil _
  | cons edge _ ih => exact .cons (BeforePage.step edge) ih

end JobChannel.HTTPS.Agent.ServiceElf.Transport
