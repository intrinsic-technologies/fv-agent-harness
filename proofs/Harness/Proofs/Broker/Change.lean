import Harness.Proofs.Broker.Decode

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}
namespace Binary

class Separate (σ : Type) [PhysicalMemory σ] [MemoryLayout σ] : Prop where
  other : ∀ (m : σ) (x y : Word) (b : UInt8), x ≠ y →
    PhysicalMemory.read (PhysicalMemory.write m x b) y = PhysicalMemory.read m y
  fetch : ∀ (m : σ) (x : Word) (v : UInt8),
    MemoryLayout.CodeByte m x v ↔ PhysicalMemory.read m x = some v

variable [DataModel σ] {lo hi : Nat}

structure Change (s t : X86.State σ) (lo hi : Nat) : Prop where
  rights : ∀ {ty a n}, DataModel.Accessible ty s.external a n →
    DataModel.Accessible ty t.external a n
  other : ∀ x : Word, x.toNat < lo ∨ hi ≤ x.toNat →
    PhysicalMemory.read t.external x = PhysicalMemory.read s.external x

theorem Change.still (h : t.external = s.external) : Change s t lo hi :=
  ⟨by rw [h]; exact fun a => a,by rw [h]; exact fun _ _ => rfl⟩

theorem Change.expand {a b : Nat} (h : Change s t lo hi) (x : a ≤ lo) (y : hi ≤ b) :
    Change s t a b := ⟨h.rights,fun _ z => h.other _ (by omega)⟩

theorem Change.then (h : Change s t lo hi) (k : Change t u lo hi) :
    Change s u lo hi := ⟨fun r => k.rights (h.rights r),
      fun x z => (k.other x z).trans (h.other x z)⟩

theorem Change.read (h : Change s t lo hi) {v : Word} {n : Nat} (r : DataReadable s v n) :
    DataReadable t v n := ⟨r.low,h.rights r.mem⟩

theorem Change.write (h : Change s t lo hi) {v : Word} {n : Nat} (r : DataWritable s v n) :
    DataWritable t v n := ⟨r.low,h.rights r.mem,r.safe⟩

theorem Change.resident (h : Change s t lo hi) {v : Word} {b : Bytes}
    (r : Resident s.external v b) (under : v.toNat + b.length ≤ lo) (small : lo ≤ 2^64) :
    Resident t.external v b := by
  apply r.kept (Nat.le_refl _)
  intro i lt
  apply h.other
  left
  rw [bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega

theorem Change.above (h : Change s t lo hi) {v : Word} (lt : hi ≤ v.toNat)
    (r : DataReadable s v 8) : memLoad t.external v 64 = memLoad s.external v 64 := by
  have lim : v.toNat + 8 ≤ 2^64 := Nat.le_trans r.low MemoryLayout.limit_le
  apply memLoad_congr
  intro i hi
  have bound : i < 8 := hi
  unfold memByte
  rw [h.other]
  right
  rw [BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega

variable [Separate σ]

theorem Change.mapped (h : Change s t lo hi) {img : ByteArray}
    (init : Mapped img s) (below : Startup.base img + fileSize img ≤ lo) (small : lo ≤ 2^64) :
    Mapped img t := by
  intro i lt
  have m := init i lt
  dsimp only at m ⊢
  refine ⟨m.1,?_⟩
  rw [Separate.fetch,h.other]
  · exact (Separate.fetch ..).mp m.2
  left
  rw [BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega

theorem store {x : Word} {n : Nat} {v : BitVec n}
    (m : t.external = memStore s.external x v) (fits : x.toNat + n/8 ≤ 2^64) :
    Change s t x.toNat (x.toNat+n/8) := by
  constructor
  · intro ty a k ok
    rw [m,memStore]
    suffices grow : ∀ (ns : List Nat) (mem : σ), DataModel.Accessible ty mem a k →
        DataModel.Accessible ty (ns.foldl (fun mem i =>
          PhysicalMemory.write mem (x + BitVec.ofNat 64 i) (UInt8.ofNat (v.toNat >>> (8*i))))
          mem) a k from grow _ _ ok
    intro ns
    induction ns with
    | nil => exact fun _ h => h
    | cons _ _ ih => exact fun _ h => ih _ (DataModel.accessible_write _ _ h)
  · intro y off
    rw [m,memStore]
    suffices kept : ∀ (ns : List Nat) (mem : σ), (∀ i ∈ ns, i < n/8) →
        PhysicalMemory.read (ns.foldl (fun mem i =>
          PhysicalMemory.write mem (x + BitVec.ofNat 64 i) (UInt8.ofNat (v.toNat >>> (8*i))))
          mem) y = PhysicalMemory.read mem y from kept _ _ (by intro j hj; exact List.mem_range.mp hj)
    intro ns
    induction ns with
    | nil => exact fun _ _ => rfl
    | cons i ns ih =>
      intro mem bound
      have hi := bound i List.mem_cons_self
      rw [List.foldl_cons,ih _ (fun j hj => bound j (List.mem_cons_of_mem _ hj)),Separate.other]
      intro eq
      rw [← eq] at off
      rw [BitVec.toNat_add_of_lt (by rw [BitVec.toNat_ofNat]; omega),BitVec.toNat_ofNat] at off
      omega

end Binary

end JobChannel.Broker.Linked
