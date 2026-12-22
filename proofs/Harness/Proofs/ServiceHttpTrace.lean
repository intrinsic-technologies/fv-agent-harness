import Harness.Proofs.ServiceHttpDispatch
import Harness.Proofs.ServiceSecureBlock

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Secure (Environment Mixed MbedTlsContract NetTransportContract Disclosure
  externalBytes verifiedAddr)

variable {σ : Type} {s t u : X86.State σ} {env : Environment σ}
    {es fs : List (Secure.Event σ)} {d : Disclosure σ} {allow : Bool}

def ClockSite (a : X86.State σ) : Prop :=
  a.RIP = pcAt 0x279 ∨ a.RIP = pcAt 0x12a6

def restricted (env : Environment σ) (allow : Bool) : Environment σ where
  external f a b := env.external f a b ∧ (allow = true ∨ f ≠ .mbedtls_ssl_write)
  syscall a b := env.syscall a b ∧ ClockSite a

def Clocks (es : List (Secure.Event σ)) : Prop :=
  ∀ a b, Secure.Event.syscall a b ∈ es → ClockSite a

def NoWrites (es : List (Secure.Event σ)) : Prop :=
  ∀ a b, Secure.Event.external .mbedtls_ssl_write a b ∉ es

def Silent (env : Environment σ) (d : Disclosure σ) : Prop :=
  ∀ f a b, f ≠ .mbedtls_ssl_write → env.external f a b →
    d.elsewhere f a b = [] ∧ d.authenticated f a b = []

theorem Clocks.join (a : Clocks es) (b : Clocks fs) : Clocks (es ++ fs) :=
  fun x y h => (List.mem_append.mp h).elim (a x y) (b x y)

theorem NoWrites.join (a : NoWrites es) (b : NoWrites fs) : NoWrites (es ++ fs) :=
  fun x y h => (List.mem_append.mp h).elim (a x y) (b x y)

variable [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]

theorem original (p : Mixed (restricted env allow) s t es) :
    Mixed env s t es ∧ Clocks es ∧ (allow = false → NoWrites es) := by
  induction p with
  | walk w => exact ⟨.walk w,fun _ _ h => by contradiction,fun _ _ _ h => by contradiction⟩
  | external ip step =>
    refine ⟨.external ip step.1,fun _ _ h => by simp at h,?_⟩
    intro no a b h
    have ne := step.2.resolve_left (by rw [no]; decide)
    simp only [List.mem_singleton,Secure.Event.external.injEq] at h
    exact ne h.1.symm
  | syscall ip ready mapping pin step =>
    refine ⟨.syscall ip ready mapping pin step.1,?_,fun _ _ _ h => by simp at h⟩
    intro a b h
    simp only [List.mem_singleton,Secure.Event.syscall.injEq] at h
    rw [h.1]
    exact step.2
  | join _ _ left right =>
    exact ⟨left.1.join right.1,left.2.1.join right.2.1,
      fun no => (left.2.2 no).join (right.2.2 no)⟩

theorem unobserved (p : Mixed (restricted env false) s t es) (silent : Silent env d) :
    externalBytes d.elsewhere es = [] ∧ externalBytes d.authenticated es = [] := by
  induction p with
  | walk | syscall => exact ⟨rfl,rfl⟩
  | external _ step =>
    obtain ⟨none,nil⟩ := silent _ _ _ (step.2.resolve_left (by decide)) step.1
    simp only [externalBytes,none,nil,List.nil_append,and_self]
  | join _ _ l r =>
    rw [externalAppend,externalAppend,l.1,r.1,l.2,r.2]
    exact ⟨rfl,rfl⟩

variable [DataModel σ] {value : Clock.Reading}

theorem sourceRestricted (h : Secure.ClockSource env) :
    Secure.ClockSource (restricted env allow) := by
  intro a site syscall arg one two
  obtain ⟨b,v,edge,result⟩ := h a site syscall arg one two
  exact ⟨b,v,⟨edge,.inl site.ip⟩,result⟩

theorem readRestricted (h : MbedTlsContract.Read env) :
    MbedTlsContract.Read (restricted env false) := by
  constructor
  intro a entry args
  obtain ⟨b,r⟩ := h.read a entry args
  exact ⟨b,⟨r.event,.inr (by decide)⟩,r.ready,r.rip,r.sp,r.kept,r.delta,r.flags,r.bytes⟩

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
