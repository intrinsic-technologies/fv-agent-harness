import Harness.Proofs.Controller.ParseLayout

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Controller
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

namespace Parsing
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {cnt size calls start idx seen next off : Nat}
  {ch tag : UInt8} {name body rest : Bytes} {keys olds : List Bytes}
  {item : Harness.Item} {batch todo : List Harness.Item} {call : Harness.Call}

structure Limit where
  items : Nat
  names : Nat
  count : Bool

def locals : Limit := ⟨row 8,key 4096,false⟩
def fields (i off : Nat) : Limit := ⟨row i + off,key 4096,false⟩
def names (k : Nat) : Limit := ⟨row 8,key k,true⟩
def arrays (i k : Nat) : Limit := ⟨row i,key k,true⟩

def Limit.allows (p : Limit) (a : Nat) : Prop :=
  (p.count = true ∧ seenAddr.toNat ≤ a ∧ a < usedAddr.toNat) ∨
  (p.items ≤ a ∧ a < row 8) ∨ (p.names ≤ a ∧ a < key 4096) ∨
  (scratch.toNat ≤ a ∧ a < savedSP.toNat)

structure Patch (s t : X86.State σ) (p : Limit) : Prop where
  change : Binary.Change s t seenAddr.toNat savedSP.toNat
  same : ∀ x : Word, ¬p.allows x.toNat → PhysicalMemory.read t.external x =
    PhysicalMemory.read s.external x

variable {p q : Limit}

theorem Patch.still (eq : t.external = s.external) : Patch s t p :=
  ⟨.still eq,fun x _ => by rw [eq]⟩

theorem Patch.then (a : Patch s t p) (b : Patch t u p) : Patch s u p :=
  ⟨a.change.then b.change,fun x h => (b.same x h).trans (a.same x h)⟩

theorem Patch.expand (h : Patch s t p) (a : q.items ≤ p.items) (b : q.names ≤ p.names)
    (c : p.count = true → q.count = true) : Patch s t q := by
  refine ⟨h.change,?_⟩
  intro x out
  apply h.same
  intro hit
  apply out
  rcases hit with ⟨on,r⟩ | ⟨y,z⟩ | ⟨y,z⟩ | saved
  · exact .inl ⟨c on,r⟩
  · exact .inr (.inl ⟨Nat.le_trans a y,z⟩)
  · exact .inr (.inr (.inl ⟨Nat.le_trans b y,z⟩))
  · exact .inr (.inr (.inr saved))

theorem Patch.ofRange (h : Binary.Change s t lo hi) (l : seenAddr.toNat ≤ lo)
    (r : hi ≤ savedSP.toNat) (inside : ∀ x, lo ≤ x → x < hi → p.allows x) :
    Patch s t p := by
  refine ⟨h.expand l r,?_⟩
  intro x no
  apply h.other
  by_cases low : lo ≤ x.toNat
  · exact .inr (Nat.le_of_not_gt (fun high => no (inside _ low high)))
  · exact .inl (Nat.lt_of_not_ge low)

theorem Patch.local (h : Binary.Change s t lo hi) (l : scratch.toNat ≤ lo)
    (r : hi ≤ savedSP.toNat) : Patch s t p :=
  Patch.ofRange h (Nat.le_trans (by decide : seenAddr.toNat ≤ scratch.toNat) l) r
    (fun _ a b => .inr (.inr (.inr ⟨Nat.le_trans l a,Nat.lt_of_lt_of_le b r⟩)))

theorem Patch.field (h : Binary.Change s t lo hi) (l : row i + off ≤ lo)
    (r : hi ≤ row 8) : Patch s t (fields i off) := by
  have low : seenAddr.toNat ≤ row 0 := by decide
  have le := rowOrder (i := 0) (Nat.zero_le i)
  exact Patch.ofRange h (by omega) (Nat.le_trans r (by decide))
    (fun _ a b => .inr (.inl ⟨Nat.le_trans l a,Nat.lt_of_lt_of_le b r⟩))

theorem Patch.addName (h : Binary.Change s t lo hi) (l : key k ≤ lo)
    (r : hi ≤ key 4096) : Patch s t (names k) := by
  have low : seenAddr.toNat ≤ key 0 := by decide
  have le := keyOrder (i := 0) (Nat.zero_le k)
  exact Patch.ofRange h (by omega) (Nat.le_trans r (by decide))
    (fun _ a b => .inr (.inr (.inl ⟨Nat.le_trans l a,Nat.lt_of_lt_of_le b r⟩)))

theorem Patch.counter (h : Binary.Change s t seenAddr.toNat (seenAddr.toNat+4)) :
    Patch s t (names k) := by
  exact Patch.ofRange h (Nat.le_refl _) (by decide)
    (fun _ a b => .inl ⟨rfl,a,b⟩)

theorem Patch.load (h : Patch s t p) (bound : x.toNat + n/8 ≤ 2^64)
    (off : ∀ a, x.toNat ≤ a → a < x.toNat + n/8 → ¬p.allows a) :
    memLoad t.external x n = memLoad s.external x n := by
  apply memLoad_congr
  intro j lt
  unfold memByte
  rw [h.same]
  apply off <;> rw [BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega

theorem Patch.bytes (h : Patch s t p) (src : Resident s.external x raw)
    (bound : x.toNat + raw.length ≤ 2^64)
    (off : ∀ a, x.toNat ≤ a → a < x.toNat + raw.length → ¬p.allows a) :
    Resident t.external x raw := by
  apply src.kept (Nat.le_refl _)
  intro j lt
  apply h.same
  apply off <;> rw [bumpNat (by omega)] <;> omega

end Parsing

end JobChannel.Controller
