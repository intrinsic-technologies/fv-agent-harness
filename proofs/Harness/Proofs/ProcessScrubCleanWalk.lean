import Harness.Proofs.ProcessScrubWalk

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86Proofs

@[instance_reducible] def SiteScope.noFill : SiteScope where
  allowed i := if i = 0x90 then False else True
  ack := by
    intro i h
    unfold AckSite at h
    rw [ite_eq_right (by omega)]
    trivial

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] {s t u : X86.State σ}

abbrev CleanProtectedWalk (s t : X86.State σ) : Prop :=
  ProtectedWalk (zone := SiteScope.noFill) s t

namespace CleanProtectedWalk

theorem step (h : CertStep (zone := SiteScope.noFill) s t) : CertStep s t := by
  obtain ⟨next,ready,op,ip,pin,pre,code,low,site,safe⟩ := h
  refine ⟨next,ready,op,ip,pin,pre,code,low,?_,safe⟩
  have permission : @SiteScope.allowed SiteScope.all op.off := True.intro
  cases site
  constructor <;> assumption

theorem miss (h : CertStep (zone := SiteScope.noFill) s t) : s.RIP ≠ pcAt 0x90 := by
  obtain ⟨_,_,op,ip,_,_,_,low,site,_⟩ := h
  have permitted := SiteAt.allowed (zone := SiteScope.noFill) site
  change (if op.off = 0x90 then False else True) at permitted
  intro eq
  have addr := congrArg BitVec.toNat (ip.symm.trans eq)
  change (BitVec.ofNat 64 0x100000000 + BitVec.ofNat 64 op.off).toNat = 0x100000090 at addr
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat] at addr
  rw [ite_eq_left (by omega)] at permitted
  exact permitted

theorem ofStep (h : CertStep s t) (away : s.RIP ≠ pcAt 0x90) :
    CertStep (zone := SiteScope.noFill) s t := by
  obtain ⟨next,ready,op,ip,pin,pre,code,low,site,safe⟩ := h
  have ne : op.off ≠ 0x90 := fun eq => away (ip.trans (congrArg pcAt eq))
  have permission : @SiteScope.allowed SiteScope.noFill op.off := by
    change if op.off = 0x90 then False else True
    rw [ite_eq_right ne]
    trivial
  refine CertStep.mk (zone := SiteScope.noFill) next ready ⟨op,ip,pin,pre,code,low,?_,safe⟩
  cases site
  apply SiteAt.mk (zone := SiteScope.noFill) <;> assumption

theorem nil (s : X86.State σ) : CleanProtectedWalk s s :=
  ProtectedWalk.nil (zone := SiteScope.noFill) s

theorem one (edge : CertStep s t) (keep : ProtectedWrite s t)
    (target : ProtectedTarget t) (away : s.RIP ≠ pcAt 0x90) : CleanProtectedWalk s t :=
  ProtectedWalk.one (zone := SiteScope.noFill) (ofStep edge away) keep target

theorem join (left : CleanProtectedWalk s u) (right : CleanProtectedWalk u t) :
    CleanProtectedWalk s t :=
  ProtectedWalk.join (zone := SiteScope.noFill) left right

theorem forget (h : CleanProtectedWalk s t) : ProtectedWalk s t := by
  induction h with
  | nil => exact .nil _
  | cons edge keep target _ ih => exact .cons (step edge) keep target ih

theorem forgetWalk (h : CertWalk (zone := SiteScope.noFill) s t) : CertWalk s t := by
  induction h with
  | nil => exact .nil _
  | cons edge _ ih => exact .cons (step edge) ih

theorem ofGuarded (h : ProtectedWalk s t) (guarded : CertWalk (zone := SiteScope.noFill) s t) :
    CleanProtectedWalk s t := by
  induction h with
  | nil => exact ProtectedWalk.nil (zone := SiteScope.noFill) _
  | cons edge keep target _ ih =>
    cases guarded with
    | nil => exact ProtectedWalk.nil (zone := SiteScope.noFill) _
    | cons first rest =>
      cases CoreTransfer.deterministic edge.next (CertStep.next (zone := SiteScope.noFill) first)
      exact ProtectedWalk.cons (zone := SiteScope.noFill) first keep target (ih rest)

end CleanProtectedWalk
end JobChannel.HTTPS.Agent.ServiceElf.Transport
