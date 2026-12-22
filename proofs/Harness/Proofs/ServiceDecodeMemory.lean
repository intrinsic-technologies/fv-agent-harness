import Harness.Proofs.Service.ElfBytes
import Harness.Proofs.Broker.PutBlock

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness

def Area (x : Word) (n : Nat) :=
  (0x100fe7db0 ≤ x.toNat ∧ x.toNat+n ≤ 0x1013e7db0) ∨
  (0x103ef1000 ≤ x.toNat ∧ x.toNat+n ≤ 0x103ff0000) ∨
  (0x1008a7744 ≤ x.toNat ∧ x.toNat+n ≤ 0x100de79a4) ∨
  (0x1003666b0 ≤ x.toNat ∧ x.toNat+n ≤ 0x1004666b0) ∨
  (0x100466740 ≤ x.toNat ∧ x.toNat+n ≤ 0x100866740)

def SpanAt (x : Word) (n j : Nat) := x.toNat ≤ j ∧ j < x.toNat+n

def PrivateByte (j : Nat) :=
  (0x103ef0000 ≤ j ∧ j < 0x103ef1000) ∨
  (0x100de79a4 ≤ j ∧ j < 0x100de7db0)

theorem bump_nat (x : Word) (i : Nat) (hi : x.toNat + i < 2^64) :
    (bump x i).toNat = x.toNat + i := by
  rw [bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega

theorem sub_nat {x v : Word} (h : v.toNat ≤ x.toNat) :
    (x-v).toNat = x.toNat-v.toNat := BitVec.toNat_sub_of_le h

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]

structure Loaded (m : σ) : Prop where
  text : ∀ s : X86.State σ, s.external = m → Mapped image s
  readable : ∀ s : X86.State σ, s.external = m → ∀ x n, Area x n → DataReadable s x n
  writable : ∀ s : X86.State σ, s.external = m → ∀ x n, Area x n → DataWritable s x n

structure Changed (m m' : σ) (P : Nat → Prop) : Prop where
  keep : ∀ x : Word, ¬ P x.toNat → PhysicalMemory.read m' x = PhysicalMemory.read m x
  live : Loaded m → Loaded m'
  rights : ∀ {ty a n}, DataModel.Accessible ty m a n → DataModel.Accessible ty m' a n

variable {m m' m'' : σ} {s t a u : X86.State σ} {x y : Word} {P Q : Nat → Prop}
  {n i j k : Nat} {b : UInt8} {xs ys raw out buf : Bytes} {c : Region}

theorem Loaded.read (h : Loaded t.external) (hx : Area x n) : DataReadable t x n :=
  h.readable t rfl x n hx

theorem Loaded.write (h : Loaded t.external) (hx : Area x n) : DataWritable t x n :=
  h.writable t rfl x n hx

theorem Loaded.code (h : Loaded t.external) (f : c.found image) : CodeIn c.code t :=
  ServiceElf.slice_code (h.text t rfl) f

theorem Changed.refl : Changed m m P := ⟨fun _ _ => rfl,id,fun h => h⟩

theorem Changed.widen (d : Changed m m' P) (inc : ∀ j, P j → Q j) : Changed m m' Q :=
  ⟨fun x h => d.keep x (h ∘ inc _),d.live,d.rights⟩

theorem Changed.trans (p : Changed m m' P) (q : Changed m' m'' P) : Changed m m'' P :=
  ⟨fun x h => (q.keep x h).trans (p.keep x h),q.live ∘ p.live,fun h => q.rights (p.rights h)⟩

theorem Changed.load (d : Changed m m' P) (x : Word) (n : Nat)
    (small : x.toNat+n/8 ≤ 2^64)
    (off : ∀ j, x.toNat ≤ j → j < x.toNat+n/8 → ¬ P j) :
    memLoad m' x n = memLoad m x n := by
  apply memLoad_congr
  intro i hi
  have sum := bump_nat x i (by omega)
  unfold bump at sum
  unfold memByte
  rw [d.keep _ (off _ (by omega) (by omega))]

theorem Changed.bytes (d : Changed m m' P) (input : Resident m x xs)
    (small : x.toNat + xs.length ≤ 2^64)
    (off : ∀ j, x.toNat ≤ j → j < x.toNat+xs.length → ¬ P j) :
    Resident m' x xs := by
  refine input.kept (Nat.le_refl _) ?_
  intro i hi
  have := bump_nat x i (by omega)
  exact d.keep _ (off _ (by omega) (by omega))

theorem change [Separate σ] (m : σ) (x : Word) {n : Nat} (v : BitVec n)
    (bound : 0x10002e000 ≤ x.toNat ∧ x.toNat+n/8 ≤ 2^64) :
    Changed m (memStore m x v) (SpanAt x (n/8)) := by
  have off (y : Word) (hy : ¬ SpanAt x (n/8) y.toNat) :
      PhysicalMemory.read (memStore m x v) y = PhysicalMemory.read m y := by
    unfold memStore
    suffices kept : ∀ (ns : List Nat) (mem : σ), (∀ i ∈ ns, i < n/8) →
        PhysicalMemory.read (ns.foldl (fun mem i =>
          PhysicalMemory.write mem (x + BitVec.ofNat 64 i) (UInt8.ofNat (v.toNat >>> (8*i))))
          mem) y = PhysicalMemory.read mem y from kept _ _ (by intro j hj; exact List.mem_range.mp hj)
    intro ns
    induction ns with
    | nil => exact fun _ _ => rfl
    | cons i ns ih =>
      intro mem lim
      have hi := lim i List.mem_cons_self
      rw [List.foldl_cons,ih _ (fun j hj => lim j (List.mem_cons_of_mem _ hj)),Separate.other]
      intro eq
      have h := bump_nat x i (by omega)
      unfold bump at h
      rw [eq] at h
      unfold SpanAt at hy
      omega

  have ch (s : X86.State σ) (e : s.external = memStore m x v) :
      Binary.Change { s with external := m } s x.toNat (x.toNat + n/8) :=
    Binary.store (s := {s with external := m}) (t := s) (v := v) e bound.2
  refine ⟨off,fun h => ⟨?_,?_,?_⟩,?_⟩
  · intro s eq
    exact (ch s eq).mapped (h.text _ rfl)
      (by rw [ServiceElf.address,ServiceElf.width]; change 0x100000000 + _ ≤ _; omega) (by omega)
  · exact fun s eq _ _ hx => (ch s eq).read (h.readable _ rfl _ _ hx)
  · exact fun s eq _ _ hx => (ch s eq).write (h.writable _ rfl _ _ hx)

  · intro ty a k ok
    rw [memStore]
    suffices grow : ∀ (ns : List Nat) (mem : σ), DataModel.Accessible ty mem a k →
        DataModel.Accessible ty (ns.foldl (fun mem i =>
          PhysicalMemory.write mem (x + BitVec.ofNat 64 i) (UInt8.ofNat (v.toNat >>> (8*i))))
          mem) a k from grow _ _ ok
    intro ns
    induction ns with
    | nil => exact fun _ h => h
    | cons _ _ ih => exact fun _ h => ih _ (DataModel.accessible_write _ _ h)

theorem Loaded.self (h : Loaded s.external) (x : Word) {n : Nat} (v : BitVec n)
    (hx : Area x (n/8)) (whole : n % 8 = 0) (small : n ≤ 128) :
    memLoad (memStore s.external x v) x n = v :=
  memLoad_memStore_of_accessible _ x whole small v (h.write (t := s) hx).mem (h.write (t := s) hx).low

end JobChannel.HTTPS.Agent.ServiceElf.Decode
