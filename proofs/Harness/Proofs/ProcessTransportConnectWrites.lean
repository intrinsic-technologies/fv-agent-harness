import Harness.Proofs.ProcessTransportConnectRetry
import Harness.Proofs.ProcessTransportConnectShutdown
import Harness.Proofs.ProcessTransportConnectFailure
import Harness.Proofs.ProcessTransportConnectAccess
import Harness.Proofs.ServiceSecureContract

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {s t u : X86.State σ} {top lo hi depth n : Nat} {vs : List Word}
    {cfg : FilterConfig} {z : Socket} {timeout : Bool} {ra : Word}

structure ConnectWrites (s t : X86.State σ) (top : Nat) : Prop where
  change : Binary.Change s t dataStart top
  gap : ∀ x : Word, 0x100060128 ≤ x.toNat → x.toNat < globalEnd →
    PhysicalMemory.read t.external x = PhysicalMemory.read s.external x
  guard : ∀ x : Word, ((0x10002e010 ≤ x.toNat ∧ x.toNat < 0x10002e078) ∨
      (0x100060118 ≤ x.toNat ∧ x.toNat < 0x100060128)) →
    PhysicalMemory.read t.external x = PhysicalMemory.read s.external x

namespace ConnectWrites

theorem same (h : t.external = s.external) : ConnectWrites s t top :=
  ⟨.still h,fun _ _ _ => by rw [h],fun _ _ => by rw [h]⟩

theorem join (h : ConnectWrites s t top) (k : ConnectWrites t u top) : ConnectWrites s u top :=
  ⟨h.change.then k.change,fun x l r => (k.gap x l r).trans (h.gap x l r),
    fun x ok => (k.guard x ok).trans (h.guard x ok)⟩

theorem widen (h : ConnectWrites s t hi) (le : hi ≤ top) : ConnectWrites s t top :=
  ⟨h.change.expand (Nat.le_refl _) le,h.gap,h.guard⟩

theorem stack (h : Binary.Change s t lo hi) (away : globalEnd ≤ lo) (le : hi ≤ top) :
    ConnectWrites s t top := by
  refine ⟨h.expand (Nat.le_trans (by decide) away) le,fun x _ lt => h.other x
    (.inl (Nat.lt_of_lt_of_le lt away)),?_⟩
  intro x ok
  unfold globalEnd at away
  exact h.other x (by omega)

theorem field (h : Binary.Change s t lo hi) (high : globalEnd ≤ top)
    (net : dataStart ≤ lo ∧ hi ≤ 0x100060118 ∧ (hi ≤ 0x10002e010 ∨ 0x10002e078 ≤ lo)) :
    ConnectWrites s t top := by
  unfold globalEnd at high
  refine ⟨h.expand net.1 (by omega),fun x ge _ => h.other x (by omega),?_⟩
  intro x ok
  exact h.other x (by omega)

theorem callee (h : Binary.Change s t dataStart top) (room : globalEnd + depth ≤ top)
    (gap : ∀ x : Word, 0x100060128 ≤ x.toNat → x.toNat + depth < top →
      PhysicalMemory.read t.external x = PhysicalMemory.read s.external x)
    (guard : ∀ x : Word, ((0x10002e010 ≤ x.toNat ∧ x.toNat < 0x10002e078) ∨
        (0x100060118 ≤ x.toNat ∧ x.toNat < 0x100060128)) →
      PhysicalMemory.read t.external x = PhysicalMemory.read s.external x) :
    ConnectWrites s t top :=
  ⟨h,fun x ge lt => gap x ge (by omega),guard⟩

theorem delta (h : ConnectWrites s t top) : Secure.Delta s t top := by
  refine ⟨h.change,?_⟩
  intro x ok
  rcases ok with app|policy|deadline|boot
  · apply h.gap <;> (try unfold globalEnd) <;> omega
  · exact h.guard x (.inl policy)
  · exact h.guard x (.inr deadline)
  · apply h.gap <;> (try unfold globalEnd) <;> omega

theorem flags (h : ConnectWrites s t top) (x : Word) (ok : Secure.Flag x) :
    PhysicalMemory.read t.external x = PhysicalMemory.read s.external x := by
  rcases ok with rfl|rfl|rfl <;> exact h.gap _ (by decide) (by decide)

end ConnectWrites

theorem SetupResult.protect (h : SetupResult s t) (room : globalEnd + 8 ≤ (stackPtr s).toNat) :
    ConnectWrites s t (stackPtr s).toNat := by
  obtain ⟨u,du,dt⟩ := h.writes
  exact (ConnectWrites.stack du (by omega) (Nat.le_refl _)).join (.field dt (by omega) (by decide))

theorem SeedResult.protect (h : SeedResult s t) (room : globalEnd ≤ top) :
    ConnectWrites s t top := by
  obtain ⟨u,v,du,dv,dt⟩ := h.stores
  exact (ConnectWrites.field du room (by decide)).join
    ((ConnectWrites.field dv room (by decide)).join (.field dt room (by decide)))

theorem FailResult.protect (h : FailResult s t timeout n vs) (room : globalEnd ≤ top) :
    ConnectWrites s t top := by
  obtain ⟨u,du,dt⟩ := h.writes
  exact (ConnectWrites.field du room (by decide)).join (.field dt room (by decide))

theorem Rearmed.protect (h : Rearmed s t n vs z) (room : globalEnd ≤ top) :
    ConnectWrites s t top := .field h.delta room (by decide)

theorem RetiredSocket.protect (h : RetiredSocket s t cfg z ra) (room : globalEnd ≤ top) :
    ConnectWrites s t top := .field h.delta room (by decide)

end JobChannel.HTTPS.Agent.ServiceElf.Transport
