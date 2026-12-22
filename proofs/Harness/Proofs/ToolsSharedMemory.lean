import Harness.Proofs.ToolsArgsProof
import Harness.Proofs.Broker.SlotModel

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace JobChannel.HTTPS.Agent.ToolsShared
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open _root_.JobChannel.Harness _root_.JobChannel.Harness.Tools ToolsArgs

def pages (i : Nat) : Bool := decide (i < 0xb0 ∨ 0x3ef0 ≤ i ∧ i < 0x3ff0)

abbrev home := Window.home (Window.large.1 1)
abbrev Mem := Virtual.Slot home pages
abbrev CPU := X86.State Mem

-- The compiler is mapped for installer reads, outside both data and stack writes.
def Area (x : Word) (n : Nat) :=
  (0x100003000 ≤ x.toNat ∧ x.toNat+n ≤ 0x100047000) ∨
  (0x103ef0000 ≤ x.toNat ∧ x.toNat+n ≤ 0x103ff0000)

def SpanAt (x : Word) (n j : Nat) := x.toNat ≤ j ∧ j < x.toNat+n

structure Loaded (m : Mem) : Prop where
  text : ∀ s : CPU, s.external = m → Mapped ToolsElf.image s
  ro : ∀ j < 0x8670, PhysicalMemory.read m (bump 0x100003000 j) =
    some (Kernel.Spec.Elf.baByte ToolsElf.image (0x4000+j))
  compiler : ∀ j < 0x68320, PhysicalMemory.read m (bump 0x100047000 j) =
    some (Kernel.Spec.Elf.baByte ToolsElf.image (0xe000+j))
  area : ∀ x n, Area x n → Virtual.Usable m x n

structure Changed (m m' : Mem) (P : Nat → Prop) : Prop where
  keep : ∀ x : Word, ¬ P x.toNat → PhysicalMemory.read m' x = PhysicalMemory.read m x
  live : Loaded m → Loaded m'

variable {m m' m'' : Mem} {s t a u : CPU} {x y : Word} {P Q : Nat → Prop}
  {n i j k : Nat} {b : UInt8} {xs ys raw out buf : Bytes} {c : Region}

theorem area_low (h : Area x n) : x.toNat+n ≤ memoryLimit Mem := by
  change x.toNat+n ≤ 0x104000000
  unfold Area at h
  omega

theorem bump_nat (x : Word) (i : Nat) (hi : x.toNat + i < 2^64) :
    (bump x i).toNat = x.toNat + i := by
  rw [bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega

theorem Loaded.read (h : Loaded t.external) (hx : Area x n) : DataReadable t x n :=
  ⟨area_low hx,h.area x n hx⟩

theorem Loaded.write (h : Loaded t.external) (hx : Area x n) : DataWritable t x n :=
  ⟨area_low hx,h.area x n hx,(h.area x n hx).1⟩

theorem Loaded.code (h : Loaded t.external) (f : c.found ToolsElf.image) : CodeIn c.code t :=
  slice_code ToolsElf.startup (h.text t rfl) f

theorem Loaded.bytes (h : Loaded t.external) (d : Resident t.external x xs)
    (hx : Area x xs.length) : ByteSource t x xs := by
  refine ⟨fun i hi => h.read ?_,d⟩
  unfold Area at hx ⊢
  rw [bump_nat _ _ (by omega)]
  omega

theorem Changed.refl : Changed m m P := ⟨fun _ _ => rfl,id⟩

theorem Changed.widen (d : Changed m m' P) (inc : ∀ j, P j → Q j) : Changed m m' Q :=
  ⟨fun x h => d.keep x (h ∘ inc _),d.live⟩

theorem Changed.trans (p : Changed m m' P) (q : Changed m' m'' P) : Changed m m'' P :=
  ⟨fun x h => (q.keep x h).trans (p.keep x h),q.live ∘ p.live⟩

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

theorem Changed.of_span (off : ∀ y : Word, ¬ SpanAt x n y.toNat →
      PhysicalMemory.read m' y = PhysicalMemory.read m y)
    (bound : 0x10000b670 ≤ x.toNat ∧ (x.toNat+n ≤ 0x100047000 ∨ 0x1000af320 ≤ x.toNat))
    (area : Loaded m → ∀ z len, Area z len → Virtual.Usable m' z len) :
    Changed m m' (SpanAt x n) := by
  refine ⟨off,fun h => ⟨?_,?_,?_,area h⟩⟩
  · intro s eq i hi
    have old := h.text {s with external := m} rfl i hi
    dsimp only at old ⊢
    refine ⟨old.1,?_⟩
    rw [eq,Separate.fetch,off]
    · exact (Separate.fetch ..).mp old.2
    have base : Startup.base ToolsElf.image = 0x100000000 := ToolsElf.startup.2.2.2.2.1
    rw [ToolsElf.width] at hi
    rw [base]
    unfold SpanAt
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · intro j hj
    have base : (0x100003000 : Word).toNat = 0x100003000 := rfl
    rw [off]
    · exact h.ro j hj
    unfold SpanAt
    rw [bump_nat _ _ (by omega)]
    omega
  · intro j hj
    have base : (0x100047000 : Word).toNat = 0x100047000 := rfl
    rw [off]
    · exact h.compiler j hj
    unfold SpanAt
    rw [bump_nat _ _ (by omega)]
    omega

theorem change (m : Mem) (x : Word) {n : Nat} (v : BitVec n)
    (bound : 0x10000c000 ≤ x.toNat ∧ x.toNat+n/8 ≤ 2^64 ∧
      (x.toNat+n/8 ≤ 0x100047000 ∨ 0x1000af320 ≤ x.toNat)) :
    Changed m (memStore m x v) (SpanAt x (n/8)) := by
  have off (y : Word) (hy : ¬ SpanAt x (n/8) y.toNat) :
      PhysicalMemory.read (memStore m x v) y = PhysicalMemory.read m y := by
    unfold memStore
    suffices kept : ∀ (ns : List Nat) (mem : Mem), (∀ i ∈ ns, i < n/8) →
        PhysicalMemory.read (ns.foldl (fun mem i =>
          PhysicalMemory.write mem (x + BitVec.ofNat 64 i) (UInt8.ofNat (v.toNat >>> (8*i))))
          mem) y = PhysicalMemory.read mem y from kept _ _ (by intro j hj; exact List.mem_range.mp hj)
    intro ns
    induction ns with
    | nil => exact fun _ _ => rfl
    | cons i ns ih =>
      intro mem lim
      have hi := lim i List.mem_cons_self
      rw [List.foldl_cons,ih _ (fun j hj => lim j (List.mem_cons_of_mem _ hj)),Virtual.read_other]
      intro eq
      have h := bump_nat x i (by omega)
      unfold bump at h
      rw [eq] at h
      unfold SpanAt at hy
      omega
  refine Changed.of_span off (by omega) ?_
  intro h z len hz
  have init := h.area z len hz
  unfold memStore
  suffices grow : ∀ (ns : List Nat) (mem : Mem), Virtual.Usable mem z len →
      Virtual.Usable (ns.foldl (fun mem i =>
        PhysicalMemory.write mem (x + BitVec.ofNat 64 i) (UInt8.ofNat (v.toNat >>> (8*i))))
        mem) z len from grow _ _ init
  intro ns
  induction ns with
  | nil => exact fun _ ok => ok
  | cons _ _ ih =>
    intro mem ok
    exact ih _ ⟨ok.1,fun i hi => MemoryLayout.write_present mem _ _ _ (ok.2 i hi)⟩

theorem Loaded.self (h : Loaded m) (x : Word) {n : Nat} (v : BitVec n)
    (hx : Area x (n/8)) (whole : n % 8 = 0) (small : n ≤ 128) :
    memLoad (memStore m x v) x n = v :=
  memLoad_memStore_of_accessible m x whole small v (h.area _ _ hx) (area_low hx)

theorem Loaded.put (h : Loaded m) (x : Word) (b : UInt8) (hx : Area x 1) :
    Resident (memStore m x b.toBitVec) x [b] := by
  intro i hi
  have hi' : i < 1 := hi
  obtain rfl : i = 0 := by omega
  rw [bump_zero]
  have w := memStore_read_self m x b.toBitVec (by decide) (h.area x 1 hx) (area_low hx) 0 (by decide)
  rw [show x + BitVec.ofNat 64 0 = x by simp] at w
  exact w.trans (congrArg some ((show ∀ b : UInt8, storedByte b.toBitVec 0 = b by decide) b))

theorem Loaded.snoc (h : Loaded m) (input : Resident m x xs)
    (hx : Area x (xs.length+1)) (lo : 0x10000c000 ≤ x.toNat) :
    Resident (memStore m (bump x xs.length) b.toBitVec) x (xs ++ [b]) := by
  unfold Area at hx
  have nat := bump_nat x xs.length (by omega)
  have d := change m (bump x xs.length) b.toBitVec (by omega)
  exact (d.bytes input (by omega) (by unfold SpanAt; intros; omega)).append
    (h.put _ _ (by unfold Area; omega))

theorem byte_load (h : PhysicalMemory.read m x = some b) : memLoad m x 8 = b.toBitVec := by
  have src : Resident m x [b] := by
    intro i lt
    have : i < 1 := lt
    obtain rfl : i = 0 := by omega
    rw [bump_zero]; exact h
  have load := resident8 src 0 (by simp)
  rw [bump_zero] at load
  exact load

theorem Loaded.atSpace (h : Loaded t.external) (v : UInt8) :
    DataReadable t (spaceAddr v) 1 ∧
    memLoad t.external (spaceAddr v) 8 = if readerSpace v then 1 else 0 := by
  have eq : spaceAddr v = bump 0x100003000 (0x320 + v.toNat) := by
    rw [spaceAddr,bump,BitVec.ofNat_add,← BitVec.add_assoc,BitVec.add_comm]
    have wide : v.toBitVec.setWidth 64 = BitVec.ofNat 64 v.toNat := by
      exact (show ∀ b : UInt8, b.toBitVec.setWidth 64 = BitVec.ofNat 64 b.toNat by decide) v
    rw [wide]
    rfl
  have base : (0x100003000 : Word).toNat = 0x100003000 := rfl
  have hi : v.toNat < 256 := v.toNat_lt
  rw [eq]
  refine ⟨h.read (by unfold Area; rw [bump_nat _ _ (by omega)]; omega),?_⟩
  have rd := h.ro (0x320 + v.toNat) (by omega)
  rw [ToolsElf.byte] at rd
  rw [byte_load rd]
  exact (show ∀ b : UInt8, (ToolsElf.atOffset (0x4000+(0x320+b.toNat))).toBitVec =
    if readerSpace b then 1 else 0 by decide +kernel) v

end JobChannel.HTTPS.Agent.ToolsShared
