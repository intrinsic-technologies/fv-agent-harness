import Harness.Proofs.ServiceSecureSet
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

namespace Setup

variable {last : Clock.Reading}

structure Continuing (s t : X86.State σ) : Prop where
  sp : stackPtr t = stackPtr s
  delta : Delta s t ((stackPtr s).toNat+24)
  same : memLoad t.external verifiedAddr 8 = memLoad s.external verifiedAddr 8
  started : memLoad t.external startedAddr 8 = memLoad s.external startedAddr 8

theorem Saved.cont (h : Saved s t) : Continuing s t :=
  ⟨h.sp,h.delta,h.flags.byte (.inl rfl),h.flags.byte (.inr (.inr rfl))⟩

theorem Continuing.join (d : Continuing s t) (e : Continuing t u) : Continuing s u :=
  ⟨e.sp.trans d.sp,d.delta.join (d.sp ▸ e.delta),e.same.trans d.same,e.started.trans d.started⟩

variable [StackModel σ] [Separate σ]

end Setup
end JobChannel.HTTPS.Agent.ServiceElf.Secure
