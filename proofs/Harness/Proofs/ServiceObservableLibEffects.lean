import Harness.Proofs.ServiceObservableLibRead
import Harness.Proofs.ServiceObservableLibSet
import Harness.Proofs.ServiceObservableLibCopy
import Harness.Proofs.ServiceSecureBlock

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Secure.Library
open ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open _root_.Harness.Spec.Headline (mbedCode)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
local notation "Fr" => Launch.Machine.Frame

variable {s t : Slot.CPU} {bs : Bytes} {lo hi top : Nat} {ra v : Word}

theorem memsetSafe (p : Fr s 0x82 1 [ra])
    (limit : ra.toNat < memoryLimit Slot.Mem) (safe : SafeReturn ra)
    (range : WriteRange s bs) (len : (gpr s 2).toNat = bs.length)
    (byte : ∀ b ∈ bs, b.toBitVec = octet s 6) :
    ∃ t, WriteEffect s t bs := by
  have l := writeLayout Ulib.memsetFound p limit range
  have count : gpr s 2 = BitVec.ofNat 64 bs.length := by rw [← len,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  obtain ⟨t,ret,walk⟩ := certMemsetRet (p.site Ulib.memsetFound) l byte count
    (by rw [← len]; exact (gpr s 2).isLt) (by rw [p.bank.top]; exact safe)
  exact ⟨t,writeEffect p range.writable ret walk⟩

theorem memset (p : Fr s 0x82 1 [ra]) (caller : mbedCode ra)
    (range : WriteRange s bs) (len : (gpr s 2).toNat = bs.length)
    (byte : ∀ b ∈ bs, b.toBitVec = octet s 6) :
    ∃ t, WriteEffect s t bs := by
  obtain ⟨limit,safe,_⟩ := libraryReturn caller
  exact memsetSafe p limit safe range len byte

theorem ReadEffect.service (h : ReadEffect s t v)
    (room : globalEnd + 8 ≤ (stackPtr s).toNat) (upper : (stackPtr s).toNat ≤ top) :
    Delta s t top ∧ SameFlags s t :=
  ⟨Delta.stack h.delta (by omega) upper,flags_stack h.delta (by omega)⟩

def PrivateRange (lo hi : Nat) : Prop :=
  (0x100060130 ≤ lo ∧ hi ≤ 0x100160678) ∨
  (0x1013e7db0 ≤ lo ∧ hi ≤ 0x103ef0000) ∨ 0x103ef1000 ≤ lo

private theorem privateEffect (h : Binary.Change s t lo hi) (private_ : PrivateRange lo hi)
    (upper : hi ≤ top) : Delta s t top ∧ SameFlags s t := by
  unfold PrivateRange at private_
  refine ⟨⟨h.expand (by unfold dataStart; omega) upper,?_⟩,?_⟩
  · intro x prot
    unfold Protected at prot
    exact h.other x (by omega)
  · intro x flag
    have bounds : x.toNat < 0x100060130 ∨ x.toNat = 0x100160678 := by
      rcases flag with rfl|rfl|rfl <;> decide
    exact h.other x (by omega)

theorem WriteEffect.service (h : WriteEffect s t bs)
    (room : globalEnd + 8 ≤ (stackPtr s).toNat) (upper : (stackPtr s).toNat ≤ top)
    (private_ : PrivateRange (gpr s 7).toNat ((gpr s 7).toNat+bs.length))
    (bound : (gpr s 7).toNat+bs.length ≤ top) :
    Delta s t top ∧ SameFlags s t := by
  obtain ⟨a,d,e⟩ := h.delta
  obtain ⟨effect,flags⟩ := privateEffect e private_ bound
  exact ⟨(Delta.stack d (by omega) upper).join effect,
    (flags_stack d (by omega)).then flags⟩

theorem WriteEffect.read (h : WriteEffect s t bs)
    (room : globalEnd + 8 ≤ (stackPtr s).toNat) (upper : (stackPtr s).toNat ≤ top)
    (input : 0x10016067c ≤ (gpr s 7).toNat ∧ (gpr s 7).toNat+bs.length ≤ inEnd) :
    ReadDelta s t top ∧ SameFlags s t := by
  obtain ⟨a,d,e⟩ := h.delta
  unfold inEnd at input
  have hi : 0x103ef1000 ≤ top := by unfold globalEnd at room; omega
  have effect : ReadDelta a t top := by
    refine ⟨e.expand (by unfold dataStart; omega) (by omega),?_⟩
    intro x prot
    unfold ReadProtected inEnd at prot
    exact e.other x (by omega)
  refine ⟨(Delta.stack d (by omega) upper).forRead.join effect,
    (flags_stack d (by omega)).then ?_⟩
  intro x flag
  have low : x.toNat < 0x10016067c := by rcases flag with rfl|rfl|rfl <;> decide
  exact e.other x (.inl (by omega))

end JobChannel.HTTPS.Agent.ServiceElf.Secure.Library
