import Harness.Proofs.ServiceSecureProgress
import Harness.Proofs.ServiceSecureClockSource
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Secure
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u root : X86.State σ} {env : Environment σ}
    {i j k n : Nat} {vs : List Word} {v a : Word} {c : Region}

variable {xs : Bytes} {ok : Bool}

structure SentBody (env : Environment σ) (s t : X86.State σ)
    (vs : List Word) (xs : Bytes) (ok : Bool) : Prop where
  point : Point t 0x177c 6 vs
  path : ∃ es used, Mixed env s t es ∧ SendTrace xs es used ok
  delta : Delta s t (stackPtr s).toNat
  sp : stackPtr t = stackPtr s
  flags : SameFlags s t
  answer : gpr t 3 = if ok then 1 else 0

theorem SentBody.prepend (h : SentBody env t u vs xs ok) (w : Walk s t)
    (eq : t.external = s.external) (sp : stackPtr t = stackPtr s) :
    SentBody env s u vs xs ok := by
  obtain ⟨_,_,mix,trace⟩ := h.path
  exact ⟨h.point,⟨_,_,mix.prepend w,trace⟩,(Delta.same eq).join (sp ▸ h.delta),h.sp.trans sp,
    (flags_same eq).then h.flags,h.answer⟩

variable [Separate σ]

variable [StackModel σ]

end JobChannel.HTTPS.Agent.ServiceElf.Secure
