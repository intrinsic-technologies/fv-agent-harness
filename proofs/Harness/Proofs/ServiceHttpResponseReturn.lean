import Harness.Proofs.ServiceHttpRequest

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Secure (Environment Mixed Disclosure MbedTlsContract NetTransportContract
  Point Delta globalEnd dataStart)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u root : X86.State σ} {ra : Word}
    {i n hi : Nat} {key body raw : Bytes} {env : Environment σ}
    {d : Disclosure σ} {blocks : List Bytes}

structure ResponseDelta (s t : X86.State σ) (hi : Nat) : Prop where
  change : Binary.Change s t dataStart hi
  fixed : Fixed s t
  keep : ∀ a : Word, afterLine ≤ a.toNat → a.toNat < rawPtr.toNat →
    PhysicalMemory.read t.external a = PhysicalMemory.read s.external a
  flags : Secure.SameFlags s t

theorem ResponseDelta.join (h : ResponseDelta s t hi) (k : ResponseDelta t u hi) :
    ResponseDelta s u hi := ⟨h.change.then k.change,h.fixed.join k.fixed,
      fun x lo top => (k.keep x lo top).trans (h.keep x lo top),h.flags.then k.flags⟩

theorem ResponseDelta.widen (h : ResponseDelta s t hi) (top : hi ≤ n) :
    ResponseDelta s t n := ⟨h.change.expand (Nat.le_refl _) top,h.fixed,h.keep,h.flags⟩

theorem InputDelta.response (h : InputDelta s t i hi) (left : i ≤ afterLine) :
    ResponseDelta s t hi :=
  ⟨h.change,h.fixed,fun x lo top =>
    h.keep x (Nat.le_trans left lo) (Nat.lt_trans top (by decide)),h.flags⟩

theorem PostPolicyDynamic.reader (h : PostPolicyDynamic env d) : Reader (restricted env false) :=
  ⟨readRestricted h.read,sourceRestricted h.clock⟩

theorem PostPolicy.reader (h : PostPolicy env d) : Reader (restricted env false) :=
  h.dynamic.reader

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
