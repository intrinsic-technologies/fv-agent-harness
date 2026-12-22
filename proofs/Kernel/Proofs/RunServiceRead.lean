import Kernel.Proofs.RunServiceRam

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open scoped Service
open Service.Shadow (octets)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

openEnaInternals

variable {m n : Ram} {c : RxCompletion} {a v p r : Nat}

theorem Field.byte {len : Nat} (h : Field m a len v) (i : Nat) (lt : i < len) :
    ramReadByte m (BitVec.ofNat 64 a + BitVec.ofNat 64 i) = octets v i := by
  rw [← BitVec.ofNat_add]
  change (peek m _).getD 0 = _
  rw [h i lt]
  rfl

theorem Field.u32 (h : Field m a 4 v) : ramReadU32 m (BitVec.ofNat 64 a) = v.toUInt32 := by
  have b₀ := h.byte 0 (by decide)
  rw [show ∀ z : Addr, z + BitVec.ofNat 64 0 = z from fun z => BitVec.add_zero z] at b₀
  have b₁ : ramReadByte m (BitVec.ofNat 64 a + 1) = octets v 1 := h.byte 1 (by decide)
  have b₂ : ramReadByte m (BitVec.ofNat 64 a + 2) = octets v 2 := h.byte 2 (by decide)
  have b₃ : ramReadByte m (BitVec.ofNat 64 a + 3) = octets v 3 := h.byte 3 (by decide)
  rw [ramReadU32,b₀,b₁,b₂,b₃]
  change word4 (octets v) 0 = _
  rw [Service.Shadow.pack]
  apply UInt32.toNat_inj.mp
  simp only [Service.Shadow.value,octets,Nat.shiftRight_eq_div_pow]
  change (v / 1 % 256 + 256 * (v / 256 % 256 + 256 *
    (v / 65536 % 256 + 256 * (v / 16777216 % 256)))) % 4294967296 = v % 4294967296
  omega

theorem Field.u16 (h : Field m a 2 v) : ramReadU16 m (BitVec.ofNat 64 a) = v.toUInt16 := by
  have low := h.byte 0 (by decide)
  rw [show ∀ z : Addr, z + BitVec.ofNat 64 0 = z from fun z => BitVec.add_zero z] at low
  have high : ramReadByte m (BitVec.ofNat 64 a + 1) = octets v 1 := h.byte 1 (by decide)
  rw [ramReadU16,low,high]
  have pack (x y : UInt8) : x.toUInt16 ||| (y.toUInt16 <<< 8) =
      (x.toNat + 256 * y.toNat).toUInt16 := by
    have widen (z : UInt8) : BitVec.ofNat 16 z.toNat = z.toBitVec.setWidth 16 := by
      change BitVec.ofNat 16 z.toBitVec.toNat = _
      rw [BitVec.ofNat_toNat]
    apply UInt16.toBitVec_inj.mp
    change _ = (UInt16.ofNat _).toBitVec
    simp only [UInt16.toBitVec_or,UInt16.toBitVec_shiftLeft,UInt8.toBitVec_toUInt16,
      UInt16.toBitVec_ofNat,UInt16.toBitVec_ofNat',BitVec.ofNat_add,BitVec.ofNat_mul,widen]
    bv_kernel
  rw [pack]
  apply UInt16.toNat_inj.mp
  simp only [octets,Nat.shiftRight_eq_div_pow]
  change (v / 1 % 256 + 256 * (v / 256 % 256)) % 65536 = v % 65536
  omega

def owner (m : Ram) (p : Nat) : Bool :=
  (ramReadU32 m (BitVec.ofNat 64 (cqBase p))).toBitVec.getLsbD 24

def Ready (m : Ram) (p : Nat) : Prop :=
  owner m p = decide (phase p 256 = 1)

def Whole (m : Ram) (p : Nat) : Prop :=
  (ramReadU32 m (BitVec.ofNat 64 (cqBase p))).toNat &&& 0x0c000000 = 0x0c000000

def Ends (c : RxCompletion) : Prop :=
  c.metadata.status.toNat &&& 0x0c000000 = 0x0c000000

theorem status_bits (p : Nat) (c : RxCompletion) :
    (status p c).toUInt32.toBitVec =
      (c.metadata.status.toBitVec &&& 0xfeffffff#32) + BitVec.ofNat 32 (phase p 256 * 0x1000000) := by
  have mask : c.metadata.status.toNat &&& 0xfeffffff =
      (c.metadata.status.toBitVec &&& 0xfeffffff#32).toNat := by
    rw [BitVec.toNat_and]
    rfl
  unfold status
  rw [mask]
  change BitVec.ofNat 32 _ = _
  rw [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem Descriptor.ready (h : Descriptor m p c) : Ready m p := by
  unfold Ready owner
  rw [h.flags.u32,status_bits]
  have cases : phase p 256 = 0 ∨ phase p 256 = 1 := by unfold phase; omega
  rcases cases with eq | eq <;> rw [eq] <;> bv_kernel

theorem Descriptor.whole (h : Descriptor m p c) : Whole m p ↔ Ends c := by
  have eq : (status p c).toUInt32.toBitVec &&& 0x0c000000#32 =
      c.metadata.status.toBitVec &&& 0x0c000000#32 := by
    rw [status_bits]
    have cases : phase p 256 = 0 ∨ phase p 256 = 1 := by unfold phase; omega
    rcases cases with eq | eq <;> rw [eq] <;> bv_kernel
  have mask := congrArg BitVec.toNat eq
  rw [BitVec.toNat_and,BitVec.toNat_and] at mask
  unfold Whole Ends
  rw [h.flags.u32]
  exact iff_of_eq (congrArg (fun x : Nat => x = 0x0c000000) mask)

theorem Descriptor.reads (h : Descriptor m p c) :
    ramReadU16 m (BitVec.ofNat 64 (cqBase p+4)) = c.len.toUInt16 ∧
    ramReadU16 m (BitVec.ofNat 64 (cqBase p+6)) = c.id.toUInt16 ∧
    ramReadByte m (BitVec.ofNat 64 (cqBase p+14)) = c.metadata.offset := by
  refine ⟨h.length.u16,h.request.u16,?_⟩
  have eq := h.offset.byte 0 (by decide)
  rw [show ∀ z : Addr, z + BitVec.ofNat 64 0 = z from fun z => BitVec.add_zero z] at eq
  rw [eq]
  unfold octets
  simp

theorem owner_frame (keep : Frame (Entry p) m n) : owner n p = owner m p := by
  have read (i : Nat) (lt : i < 4) :
      ramReadByte n (BitVec.ofNat 64 (cqBase p) + BitVec.ofNat 64 i) =
      ramReadByte m (BitVec.ofNat 64 (cqBase p) + BitVec.ofNat 64 i) := by
    rw [← BitVec.ofNat_add]
    apply congrArg (fun x : Option UInt8 => x.getD 0)
    apply keep
    unfold Entry cqBase
    rw [addr_nat (by omega)]
    omega
  have a := read 0 (by decide)
  rw [show ∀ z : Addr, z + BitVec.ofNat 64 0 = z from fun z => BitVec.add_zero z] at a
  have b : ramReadByte n (BitVec.ofNat 64 (cqBase p) + 1) = _ := read 1 (by decide)
  have c : ramReadByte n (BitVec.ofNat 64 (cqBase p) + 2) = _ := read 2 (by decide)
  have d : ramReadByte n (BitVec.ofNat 64 (cqBase p) + 3) = _ := read 3 (by decide)
  unfold owner ramReadU32
  rw [a,b,c,d]
  rfl

theorem next_lap (cur : Ready m p) : ¬ Ready m (p+256) := by
  have same : cqBase (p+256) = cqBase p := by unfold cqBase; omega
  unfold Ready owner phase at *
  rw [same,cur,decide_eq_decide]
  omega

theorem distinct (lo : p < r) (hi : r < p + 256) {a : Addr}
    (hp : Entry p a) : ¬ Entry r a := by
  unfold Entry cqBase at *
  omega

def Vacant (m : Ram) (p : Nat) : Prop := ∀ i, p ≤ i → i < p + 256 → ¬ Ready m i

theorem Vacant.initial (zero : ∀ i < 256, ramReadU32 m (BitVec.ofNat 64 (cqBase i)) = 0) :
    Vacant m 0 := by
  intro i _ hi
  unfold Ready owner
  rw [zero i hi,show phase i 256 = 1 by unfold phase; omega]
  decide

theorem Vacant.advance (h : Vacant m p) (c : RxCompletion) :
    Vacant (cqRam m p c) (p+1) := by
  intro i lo hi
  by_cases endLap : i = p+256
  · subst i
    exact next_lap (descriptor m p c).ready
  · intro ready
    have same : Frame (Entry i) m (cqRam m p c) :=
      (cq_outside m p c).mono (fun _ hv hp => distinct (by omega) (by omega) hp hv)
    apply h i (by omega) (by omega)
    unfold Ready at ready
    rw [owner_frame same] at ready
    exact ready

end Kernel.Proofs.Direct.RunService
