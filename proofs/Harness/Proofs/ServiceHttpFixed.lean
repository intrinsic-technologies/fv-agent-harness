import Harness.Proofs.ServiceSecureBlock

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1500000

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Secure (Delta ReadDelta globalEnd)

variable {σ : Type} [PhysicalMemory σ] {s t u : X86.State σ}
    {lo hi : Nat}

def Reserved (a : Word) : Prop :=
  (0x10002e010 ≤ a.toNat ∧ a.toNat < 0x10002e078) ∨
  (0x103ef0000 ≤ a.toNat ∧ a.toNat < 0x103ef1000)

def Fixed (s t : X86.State σ) : Prop :=
  ∀ a, Reserved a → PhysicalMemory.read t.external a = PhysicalMemory.read s.external a

theorem Fixed.same (m : t.external = s.external) : Fixed s t := fun _ _ => by rw [m]

theorem Fixed.join (h : Fixed s t) (k : Fixed t u) : Fixed s u :=
  fun a ha => (k a ha).trans (h a ha)

theorem Fixed.tables (h : Fixed s t) (a : Word) (l : 0x10002e010 ≤ a.toNat)
    (r : a.toNat < 0x10002e078) : PhysicalMemory.read t.external a = PhysicalMemory.read s.external a :=
  h a (.inl ⟨l,r⟩)

theorem Fixed.page (h : Fixed s t) (a : Word) (l : 0x103ef0000 ≤ a.toNat)
    (r : a.toNat < 0x103ef1000) : PhysicalMemory.read t.external a = PhysicalMemory.read s.external a :=
  h a (.inr ⟨l,r⟩)

variable [Bindings] [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]

theorem Fixed.tls (d : Delta s t hi) : Fixed s t := by
  intro a ha
  exact d.keep a (ha.elim (fun h => .inr (.inl h)) (fun h => .inr (.inr (.inr h))))

theorem Fixed.read (d : ReadDelta s t hi) : Fixed s t := by
  intro a ha
  exact d.keep a (ha.elim (fun h => .inr (.inl h)) (fun h => .inr (.inr (.inr h))))

theorem Fixed.stack (ch : Binary.Change s t lo hi) (low : globalEnd ≤ lo) : Fixed s t := by
  intro a ha
  unfold Reserved at ha
  unfold globalEnd at low
  exact ch.other _ (by omega)

theorem Fixed.store (ch : Binary.Change s t lo hi) (low : 0x10002e078 ≤ lo)
    (high : hi ≤ 0x103ef0000) : Fixed s t := by
  intro a ha
  unfold Reserved at ha
  exact ch.other _ (by omega)

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
