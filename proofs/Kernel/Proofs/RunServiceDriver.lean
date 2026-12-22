import Kernel.Proofs.BusMemoryWords
import Kernel.Proofs.RunServiceRing

namespace Kernel.Proofs.Direct.RunService
open X86.Machine X86Proofs Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

openEnaInternals

variable {m : Ram} {h : Nat} {c : RxCompletion} {live : List RxCompletion}
  {d : Ena.Device} {P : History}

abbrev counter (h : Nat) := (BitVec.ofNat 16 h).setWidth 32

theorem word_eq {n : Nat} (x y : BitVec n) : x = y ↔ x.toNat = y.toNat :=
  ⟨congrArg BitVec.toNat,BitVec.eq_of_toNat_eq⟩

theorem phase_test (h : Nat) : counter h &&& 0x100 = 0 ↔ phase h 256 = 1 := by
  have bit (x : BitVec 32) : (x &&& 0x100 = 0) ↔ x.extractLsb' 8 1 = 0 := by bv_kernel
  rw [bit,word_eq]
  simp only [counter,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,
    BitVec.toNat_setWidth,BitVec.toNat_ofNat,phase,BitVec.reduceToNat]
  omega

def phaseHit (h : Nat) (word : BitVec 32) :=
  ((((word >>> 24) &&& 1).setWidth 8) ^^^
    (if counter h &&& 0x100 = 0 then 1 else 0)) = 0

theorem phaseHit_iff (m : Ram) (h : Nat) :
    phaseHit h (memLoad m (BitVec.ofNat 64 (cqBase h)) 32) ↔ Ready m h := by
  let b : Uart.Bus := ⟨m,0,[],[]⟩
  have low : (BitVec.ofNat 64 (cqBase h)).toNat + 4 ≤ 2^30 := by
    unfold cqBase
    rw [addr_nat (by omega)]
    omega
  have sample : memLoad m (BitVec.ofNat 64 (cqBase h)) 32 = (ramReadU32 m (BitVec.ofNat 64 (cqBase h))).toBitVec :=
    (BusMemory.load_ram b _ 32 low).symm.trans (BusMemory.load_dword b _ low)
  have bit (x : BitVec 32) (p : Bool) :
      ((((x >>> 24) &&& 1).setWidth 8) ^^^ (if p then 1 else 0)) = 0 ↔
        x.getLsbD 24 = p := by cases p <;> bv_kernel
  rw [sample,phaseHit]
  simp only [phase_test]
  simpa only [Ready,owner,decide_eq_true_eq] using
    bit (ramReadU32 m (BitVec.ofNat 64 (cqBase h))).toBitVec (decide (phase h 256 = 1))

theorem Ring.poll (inv : Ring P h live d m) :
    phaseHit h (memLoad m (BitVec.ofNat 64 (cqBase h)) 32) ↔ live ≠ [] :=
  (phaseHit_iff _ _).trans inv.ready

theorem whole_test (m : Ram) (h : Nat) :
    (~~~(memLoad m (BitVec.ofNat 64 (cqBase h)) 32)) &&& 0x0c000000 = 0 ↔ Whole m h := by
  let b : Uart.Bus := ⟨m,0,[],[]⟩
  have low : (BitVec.ofNat 64 (cqBase h)).toNat + 4 ≤ 2^30 := by
    unfold cqBase
    rw [addr_nat (by omega)]
    omega
  have sample : memLoad m (BitVec.ofNat 64 (cqBase h)) 32 = (ramReadU32 m (BitVec.ofNat 64 (cqBase h))).toBitVec :=
    (BusMemory.load_ram b _ 32 low).symm.trans (BusMemory.load_dword b _ low)
  have mask (x : BitVec 32) :
      ((~~~x) &&& 0x0c000000 = 0) ↔ x &&& 0x0c000000 = 0x0c000000 := by bv_kernel
  rw [sample,mask,word_eq,BitVec.toNat_and]
  rfl

theorem Descriptor.operands (desc : Descriptor m h c) (small : c.id < 32)
    (fits : c.metadata.offset.toNat + c.len ≤ 2048) :
    (memLoad m (BitVec.ofNat 64 (cqBase h) + 6) 16).toNat = c.id ∧
    (memLoad m (BitVec.ofNat 64 (cqBase h) + 4) 16).toNat = c.len ∧
    (memLoad m (BitVec.ofNat 64 (cqBase h) + 14) 8).toNat = c.metadata.offset.toNat ∧
    ((~~~(memLoad m (BitVec.ofNat 64 (cqBase h)) 32)) &&& 0x0c000000 = 0 ↔ Ends c) := by
  have add (a j : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 j = BitVec.ofNat 64 (a+j) := by
    rw [BitVec.ofNat_add]
  rw [show BitVec.ofNat 64 (cqBase h) + 6 = BitVec.ofNat 64 (cqBase h+6) from add _ 6,
      show BitVec.ofNat 64 (cqBase h) + 4 = BitVec.ofNat 64 (cqBase h+4) from add _ 4,
      show BitVec.ofNat 64 (cqBase h) + 14 = BitVec.ofNat 64 (cqBase h+14) from add _ 14]
  let b : Uart.Bus := ⟨m,0,[],[]⟩
  have word (off : Nat) (bound : off ≤ 6) :
      memLoad m (BitVec.ofNat 64 (cqBase h+off)) 16 = (ramReadU16 m (BitVec.ofNat 64 (cqBase h+off))).toBitVec := by
    have low : (BitVec.ofNat 64 (cqBase h+off)).toNat + 2 ≤ 2^30 := by
      unfold cqBase
      rw [addr_nat (by omega)]
      omega
    exact (BusMemory.load_ram b _ 16 low).symm.trans (BusMemory.load_u16 b _ low)
  obtain ⟨len,req,off⟩ := desc.reads
  refine ⟨?_,?_,?_,(whole_test m h).trans desc.whole⟩
  · rw [word 6 (by decide),req]
    change c.id % 65536 = c.id
    omega
  · rw [word 4 (by decide),len]
    change c.len % 65536 = c.len
    omega
  · have low : (BitVec.ofNat 64 (cqBase h+14)).toNat + 1 ≤ 2^30 := by
      unfold cqBase
      rw [addr_nat (by omega)]
      omega
    have rd : memLoad m (BitVec.ofNat 64 (cqBase h+14)) 8 = (ramReadByte m (BitVec.ofNat 64 (cqBase h+14))).toBitVec :=
      (BusMemory.load_ram b _ 8 low).symm.trans (BusMemory.load_byte b _ low)
    rw [rd,off]
    rfl

end Kernel.Proofs.Direct.RunService
