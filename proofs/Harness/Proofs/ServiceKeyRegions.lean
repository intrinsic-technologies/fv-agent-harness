import Harness.Proofs.ServiceMainClock
import Harness.Proofs.ServiceMainBuffer

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace JobChannel.HTTPS.Agent.ServiceElf.Code
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate
open JobChannel.CoreTransfer hiding Path
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open ServiceElf.Http.Cpu
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ} {i j : Nat}
open Launch.Machine (srcAddr srcEnd dstAddr dstEnd keyAddr sizeAddr Contains)
variable {key : Option Bytes} {lo hi : Nat} {x : Word} {bs : Bytes} {n : Nat}

def sensitive (i : Nat) : Prop :=
  (dstAddr.toNat ≤ i ∧ i < dstEnd) ∨ (srcAddr.toNat ≤ i ∧ i < srcEnd)

def apart (x : Word) (n : Nat) : Prop :=
  x.toNat + n ≤ 2^64 ∧ (x.toNat+n ≤ dstAddr.toNat ∨ dstEnd ≤ x.toNat) ∧
    (x.toNat+n ≤ srcAddr.toNat ∨ srcEnd ≤ x.toNat)

omit [Bindings] in
theorem apart.byte (safe : apart x n) (lt : i < n) : ¬ sensitive (bump x i).toNat := by
  unfold sensitive
  obtain ⟨a,b,c⟩ := safe
  rw [bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega

omit [Bindings] in
theorem apart.slice (safe : apart x n) (lt : i < n) (le : j ≤ n-i) :
    apart (bump x i) j := by
  unfold apart
  obtain ⟨a,b,c⟩ := safe
  rw [bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega

def PreservesPrivate (s t : X86.State σ) : Prop :=
  ∀ x : Word, sensitive x.toNat → PhysicalMemory.read t.external x = PhysicalMemory.read s.external x

structure KeyLive (s : X86.State σ) (key : Option Bytes) : Prop where
  page : Contains s.external srcAddr 4096 (fun _ => 0)
  rejected : key = none → Contains s.external dstAddr 1036 (fun _ => 0)
  active : ∀ bs, key = some bs → 1 ≤ bs.length ∧ bs.length ≤ 1024 ∧
    Resident s.external sizeAddr (le32 bs.length) ∧ Resident s.external keyAddr bs ∧
    ∃ mac, Resident s.external dstAddr mac ∧ mac.length = 6

section
omit [Bindings] translation events [MemoryModel σ]

theorem PreservesPrivate.then (a : PreservesPrivate s t) (b : PreservesPrivate t u) :
    PreservesPrivate s u := fun x h => (b x h).trans (a x h)

theorem PreservesPrivate.copy (p : PreservesPrivate s t)
    (mem : Resident s.external x bs) (lo : dstAddr.toNat ≤ x.toNat)
    (hi : x.toNat + bs.length ≤ dstEnd) : Resident t.external x bs := by
  intro k lt
  have limit : dstEnd ≤ 2^64 := by decide
  rw [p _ (Or.inl (by
    rw [bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega))]
  exact mem _ lt

theorem KeyLive.move (k : KeyLive s key) (p : PreservesPrivate s t) : KeyLive t key := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have bound : srcAddr.toNat + 4096 = srcEnd := rfl
    have limit : srcEnd ≤ 2^64 := by decide
    rw [p _ (Or.inr (by
      rw [bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega))]
    exact k.page _ hi
  · intro none i hi
    have bound : dstAddr.toNat + 1036 = dstEnd := rfl
    have limit : dstEnd ≤ 2^64 := by decide
    rw [p _ (Or.inl (by
      rw [bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega))]
    exact k.rejected none _ hi
  · intro bs eq
    obtain ⟨a,b,c,d,mac,r,l⟩ := k.active bs eq
    refine ⟨a,b,p.copy c (by decide) ?_,p.copy d (by decide) ?_,mac,p.copy r (by decide) ?_,l⟩
    · change sizeAddr.toNat + 4 ≤ dstEnd; decide
    · exact Nat.le_trans (Nat.add_le_add_left b _) (by decide)
    · rw [l]; decide

end

variable [DataModel σ]

theorem preserve (ch : Binary.Change s t lo hi)
    (record : hi ≤ dstAddr.toNat ∨ dstEnd ≤ lo)
    (page : hi ≤ srcAddr.toNat ∨ srcEnd ≤ lo) : PreservesPrivate s t := by
  intro x h; unfold sensitive at h
  exact ch.other _ (by omega)

theorem KeyLive.stack (k : KeyLive s key) (ch : Binary.Change s t lo hi)
    (limit : srcEnd ≤ lo) : KeyLive t key :=
  k.move (preserve ch (.inr (Nat.le_trans (by decide) limit)) (.inr limit))

variable {p file : ByteArray} {root : X86.State σ}
  {env : Secure.Environment σ} {value : Clock.Reading}

def launchKey (p file : ByteArray) : Option Bytes :=
  (Page.consume p file).1.map (fun x => x.headerValue.data.toList)

theorem Launched.held (h : Launched root s t p file) : KeyLive t (launchKey p file) := by
  obtain ⟨a,_,l,_⟩ := h.invoked
  refine ⟨l.clear,fun bad => l.invalid (Option.map_eq_none_iff.mp bad),?_⟩
  intro bs eq
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp eq
  obtain ⟨mac,_,size,data,bound,_,_⟩ := l.valid x hx
  simp only [Array.length_toList,ByteArray.size_data]
  exact ⟨bound.1,bound.2,size,data,_,mac,rfl⟩

end JobChannel.HTTPS.Agent.ServiceElf.Code
