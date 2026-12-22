import Kernel.Proofs.BusMemory
import X86Proofs.Program.ReadWrite.Store

namespace Kernel.Proofs.Direct
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace BusMemory

def ValueAt (r : Ram) (a : Addr) {n : Nat} (v : BitVec n) : Prop :=
  ∀ i, i < n / 8 → peek r (a + BitVec.ofNat 64 i) = some (storedByte v i)

variable {m : Uart.Bus} {r t : Ram} {a : Addr} {n : Nat} {v : BitVec n}

theorem ValueAt.present (h : ValueAt r a v) (i : Nat) (hi : i < n / 8) :
    (peek r (a + BitVec.ofNat 64 i)).isSome := by
  rw [h i hi]
  rfl

theorem ValueAt.frame {P : Addr → Prop} (h : ValueAt r a v) (hf : Frame P r t)
    (sub : ∀ i, i < n / 8 → P (a + BitVec.ofNat 64 i)) : ValueAt t a v :=
  fun i hi => (hf _ (sub i hi)).trans (h i hi)

theorem ValueAt.ram (h : ValueAt r a v) (hn : n % 8 = 0) : memLoad r a n = v := by
  apply memLoad_eq_of_memByte hn
  intro i hi
  change (peek r _).getD 0 = _
  rw [h i hi]
  rfl

theorem of_present (r : Ram) (a : Addr) (n : Nat)
    (h : ∀ i, i < n / 8 → (peek r (a + BitVec.ofNat 64 i)).isSome) :
    ValueAt r a (memLoad r a n) := by
  intro i hi
  rw [storedByte_memLoad r a i hi]
  change peek r _ = some ((peek r _).getD 0)
  have hp := h i hi
  cases e : peek r (a + BitVec.ofNat 64 i) with
  | none => rw [e] at hp; contradiction
  | some _ => rfl

theorem store_value (m : Uart.Bus) (a : Addr) {n : Nat} (v : BitVec n)
    (size : n / 8 ≤ 2^64) : ValueAt (memStore m a v).ram a v := by
  rw [bus_store_ram]
  exact memStore_getElem?_self_of_le m.ram a v size

theorem store_word (m : Uart.Bus) (a x : Addr) : WordAt (memStore m a x).ram a x :=
  store_value m a x (by decide)

theorem write_byte (m : Uart.Bus) (a : Addr) (v : BitVec 8) :
    memStore m a v = PhysicalMemory.write m a (UInt8.ofBitVec v) := by
  change PhysicalMemory.write m (a + BitVec.ofNat 64 0) (storedByte v 0) = _
  rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a]
  simp [storedByte]

theorem store_present (m : Uart.Bus) (a : Addr) {n : Nat} (v : BitVec n) (p : Addr)
    (h : (peek m.ram p).isSome) : (peek (memStore m a v).ram p).isSome := by
  rw [bus_store_ram]
  exact memStore_isSome m.ram a v p h

theorem load_ram_of_off (m : Uart.Bus) (a : Addr) (n : Nat)
    (off : ∀ i, i < n / 8 → a + BitVec.ofNat 64 i ≠ statusPort) :
    memLoad m a n = memLoad m.ram a n := by
  have eq : ∀ i ∈ List.range (n / 8), memByte m (a + BitVec.ofNat 64 i) =
      memByte m.ram (a + BitVec.ofNat 64 i) := by
    intro i hi
    unfold memByte
    rw [bus_byte _ _ (off _ (List.mem_range.mp hi))]
  unfold memLoad
  generalize List.range (n / 8) = items at eq ⊢
  generalize (0 : BitVec n) = init
  induction items generalizing init with
  | nil => rfl
  | cons i items ih =>
    rw [List.foldl_cons, List.foldl_cons, eq i (.head _)]
    exact ih (fun j hj => eq j (.tail _ hj)) _

theorem load_ram (m : Uart.Bus) (a : Addr) (n : Nat) (low : a.toNat + n / 8 ≤ 2^30) :
    memLoad m a n = memLoad m.ram a n :=
  load_ram_of_off m a n (fun _ hi => off_status low hi)

theorem ValueAt.load (h : ValueAt m.ram a v) (hn : n % 8 = 0)
    (low : a.toNat + n / 8 ≤ 2^30) : memLoad m a n = v :=
  (load_ram m a n low).trans (h.ram hn)

theorem load_frame {P : Addr → Prop} (m b : Uart.Bus) (a : Addr) (n : Nat)
    (low : a.toNat + n / 8 ≤ 2^30) (h : Frame P m.ram b.ram)
    (sub : ∀ i, i < n / 8 → P (a + BitVec.ofNat 64 i)) :
    memLoad b a n = memLoad m a n := by
  rw [load_ram b a n low, load_ram m a n low]
  exact memLoad_congr fun i hi => congrArg (fun x : Option UInt8 => x.getD 0) (h _ (sub i hi))

theorem load_byte (m : Uart.Bus) (a : Addr) (low : a.toNat + 1 ≤ 2^30) :
    memLoad m a 8 = (ramReadByte m.ram a).toBitVec := by
  rw [load_ram m a 8 low, memLoad_8]
  rfl

theorem load_word (m : Uart.Bus) (a : Addr) (low : a.toNat + 8 ≤ 2^30) :
    memLoad m a 64 = ramReadU64 m.ram a := by
  rw [load_ram m a 64 low]
  symm
  refine (read_word8 _ _ _ ?_).trans (pack_octets (memLoad m.ram a 64))
  exact fun i hi => (storedByte_memLoad (n := 64) m.ram a i hi).symm

theorem load_u16 (m : Uart.Bus) (a : Addr) (low : a.toNat + 2 ≤ 2^30) :
    memLoad m a 16 = (ramReadU16 m.ram a).toBitVec := by
  rw [load_ram m a 16 low]
  let v := memLoad m.ram a 16
  have h0 : ramReadByte m.ram a = UInt8.ofBitVec (v.extractLsb' 0 8) := by
    have h := storedByte_memLoad (n := 16) m.ram a 0 (by decide)
    rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a] at h
    exact h.symm
  have h1 : ramReadByte m.ram (a + 1) = UInt8.ofBitVec (v.extractLsb' 8 8) :=
    (storedByte_memLoad (n := 16) m.ram a 1 (by decide)).symm
  change v = _
  rw [ramReadU16, h0, h1]
  simp only [UInt16.toBitVec_or, UInt16.toBitVec_shiftLeft, UInt8.toBitVec_toUInt16,
    UInt16.toBitVec_ofNat]
  bv_kernel

theorem load_dword (m : Uart.Bus) (a : Addr) (low : a.toNat + 4 ≤ 2^30) :
    memLoad m a 32 = (ramReadU32 m.ram a).toBitVec := by
  rw [load_ram m a 32 low]
  let v := memLoad m.ram a 32
  have h0 : ramReadByte m.ram a = UInt8.ofBitVec (v.extractLsb' 0 8) := by
    have h := storedByte_memLoad (n := 32) m.ram a 0 (by decide)
    rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a] at h
    exact h.symm
  have h1 : ramReadByte m.ram (a + 1) = UInt8.ofBitVec (v.extractLsb' 8 8) :=
    (storedByte_memLoad (n := 32) m.ram a 1 (by decide)).symm
  have h2 : ramReadByte m.ram (a + 2) = UInt8.ofBitVec (v.extractLsb' 16 8) :=
    (storedByte_memLoad (n := 32) m.ram a 2 (by decide)).symm
  have h3 : ramReadByte m.ram (a + 3) = UInt8.ofBitVec (v.extractLsb' 24 8) :=
    (storedByte_memLoad (n := 32) m.ram a 3 (by decide)).symm
  change v = _
  rw [ramReadU32, h0, h1, h2, h3]
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
    UInt32.toBitVec_ofNat]
  bv_kernel

private theorem write_congr {r t : Ram} {a : Addr} {x y : UInt8}
    (h : r = t) (hb : x.toBitVec = y.toBitVec) :
    PhysicalMemory.write r a x = PhysicalMemory.write t a y := by
  rw [h, UInt8.toBitVec_inj.mp hb]

private theorem bits {n : Nat} (v : BitVec n) (i : Nat) :
    (storedByte v i).toBitVec = v.extractLsb' (8 * i) 8 := rfl

theorem write_dword (m : Uart.Bus) (a : Addr) (v : BitVec 32) :
    (memStore m a v).ram = ramWriteU32 m.ram a ⟨v⟩ := by
  rw [bus_store_ram]
  change (List.range 4).foldl (fun r i =>
    PhysicalMemory.write r (a + BitVec.ofNat 64 i) (storedByte v i)) m.ram = _
  rw [show List.range 4 = [0,1,2,3] by decide]
  simp only [List.foldl_cons, List.foldl_nil, ramWriteU32, ramWriteU16, BitVec.ofNat_eq_ofNat,
    BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd]
  repeat apply write_congr
  · rfl
  all_goals
    simp only [bits, UInt16.toBitVec_toUInt8, UInt32.toBitVec_toUInt16,
      UInt16.toBitVec_and, UInt32.toBitVec_and, UInt16.toBitVec_shiftRight,
      UInt32.toBitVec_shiftRight, UInt16.toBitVec_ofNat, UInt32.toBitVec_ofNat]
    bv_kernel

theorem entry_iff (a p : Addr) {n : Nat} (v : BitVec n) (b : UInt8) :
    (p,b) ∈ entries a v ↔
      ∃ i < n / 8, a + BitVec.ofNat 64 i = p ∧ storedByte v i = b := by
  simp [entries]

theorem chronological (m : Uart.Bus) (a : Addr) {n : Nat} (v : BitVec n) :
    (memStore m a v).storesRev.reverse = m.storesRev.reverse ++ entries a v := by
  rw [stores, List.reverse_append, List.reverse_reverse]

theorem ValueAt.readable [Bindings] {s : BusCpu} (h : ValueAt s.external.ram a v)
    (lo : 0x100000 ≤ a.toNat) (hi : a.toNat + n / 8 ≤ 2^30) :
    DataReadable s a (n / 8) :=
  ⟨hi, lo, h.present⟩

end BusMemory

theorem WordAt.load {m : Uart.Bus} {a x : Addr} (h : WordAt m.ram a x)
    (low : a.toNat + 8 ≤ 2^30) : memLoad m a 64 = x :=
  (BusMemory.load_word m a low).trans h.value

end Kernel.Proofs.Direct
