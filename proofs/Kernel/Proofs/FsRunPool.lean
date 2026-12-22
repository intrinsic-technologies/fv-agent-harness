import Kernel.Proofs.BusMemoryHigh
import Kernel.Proofs.AllocationMaps
import Kernel.Proofs.Footprint

namespace Kernel.Proofs.Direct.FsRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def keyPages (w : InitialWorld) : Nat := (bootSecretKeyLen w + 4095) / 4096

def poolWords : Nat := 43 * 2^30 / (4096 * 64)

theorem pool_size : c6iMetalLayout.ramfsPool.size = 4096 * (64 * poolWords) ∧
    poolWords = 0x2b000 ∧ poolWords < 0x40000 := by decide

def Reserved (w : InitialWorld) (m : Ram) : Prop :=
  ∀ b < keyPages w, (memLoad m (Allocation.bitmap (b/64)) 64).getLsbD (b%64) = true

variable {w : InitialWorld} {m : Ram} {j k n len : Nat} {a p : Addr}

theorem keyPages_bound (hw : valid w) : keyPages w ≤ 2048 := by
  have := (key_length hw).2.1
  unfold keyPages
  omega

theorem reserved_boot (hw : valid w) (h : Allocation.Maps (keyPages w) m) :
    Reserved w m := by
  intro b hb
  have := keyPages_bound hw
  exact (h.present (j := b/64) (k := b%64) (by omega) (by omega)).mpr (by omega)

theorem Reserved.free (h : Reserved w m) (hk : k < 64)
    (clear : (memLoad m (Allocation.bitmap j) 64).getLsbD k = false) :
    keyPages w ≤ 64*j+k := by
  apply Nat.le_of_not_lt
  intro low
  have used := h (64*j+k) low
  rw [show (64*j+k)/64 = j by omega, show (64*j+k)%64 = k by omega, clear] at used
  contradiction

structure PoolSpan (w : InitialWorld) (a p : Addr) (len : Nat) : Prop where
  high : BusMemory.High a p len
  start : 0x100000000 + 4096 * keyPages w ≤ p.toNat
  stop : p.toNat + len ≤ 47 * 2^30

theorem PoolSpan.sub (s : PoolSpan w a p len) (i k : Nat) (size : i+k ≤ len) :
    PoolSpan w (a + BitVec.ofNat 64 i) (p + BitVec.ofNat 64 i) k := by
  have stop := s.stop
  have start := s.start
  have eq := addr_sum p i (by omega)
  exact ⟨s.high.sub i k size, by omega, by omega⟩

theorem PoolSpan.fixed (s : PoolSpan w a p len) (hw : valid w) :
    Apart (Fixed w) p len := by
  have lo := s.start
  have hi := s.stop
  refine ⟨by omega, ?_⟩
  intro q hq
  rcases hq with im | secret | outside
  · unfold imm inText inRO at im
    omega
  · have := (payload_iff hw _ _).mp secret
    unfold keyPages at lo
    omega
  · have := (outside_bounds hw outside).2.1
    omega

theorem PoolSpan.read (s : PoolSpan w a p (n/8)) (hw : valid w)
    {x y : Uart.Bus} (eq : AgreeOutside (w.inPayload 3) x.ram y.ram) :
    memLoad x p n = memLoad y p n := by
  apply s.high.load_frame y x (P := fun q => ¬ w.inPayload 3 q) eq
  intro i hi secret
  exact ((s.fixed hw).sub i 1 (by decide) hi).not_mem (by decide) (.inr (.inl secret))

def kva (pa : Addr) : Addr :=
  if pa >>> 32 = 0 then pa else 0xffff800000000000 + pa

theorem page_span (lo : keyPages w ≤ j) (hi : j < 64 * poolWords)
    (addr : p.toNat = 0x100000000 + 4096*j) : PoolSpan w (kva p) p 4096 := by
  rw [pool_size.2.1] at hi
  have high : p >>> 32 ≠ 0 := by
    intro zero
    have eq := congrArg BitVec.toNat zero
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at eq
    change p.toNat / 2^32 = 0 at eq
    omega
  refine ⟨⟨by omega, by omega, ?_⟩, by omega, by omega⟩
  rw [kva, ite_eq_right high, BitVec.toNat_add]
  change (0xffff800000000000 + p.toNat) % 2^64 = _
  exact Nat.mod_eq_of_lt (by omega)

def blockPa (b : BitVec 32) : Addr :=
  ((b - 1).setWidth 64 <<< 12) + 0x100000000

theorem blockPa_nat (b : BitVec 32) (nz : 0 < b.toNat) :
    (blockPa b).toNat = 0x100000000 + 4096 * (b.toNat - 1) := by
  have := b.isLt
  rw [blockPa, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    BitVec.toNat_setWidth, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact nz)]
  change (((b.toNat - 1) % 2^64 * 2^12) % 2^64 + 0x100000000) % 2^64 = _
  omega

theorem file_span {b : BitVec 32} (lo : keyPages w < b.toNat)
    (hi : b.toNat ≤ 64 * poolWords) (size : k + len ≤ 4096) :
    PoolSpan w (kva (blockPa b) + BitVec.ofNat 64 k)
      (blockPa b + BitVec.ofNat 64 k) len :=
  (page_span (j := b.toNat - 1) (by omega) (by omega) (blockPa_nat b (by omega))).sub k len size

theorem Reserved.zero_page (h : Reserved w m) (hj : j < poolWords) (hk : k < 64)
    (clear : (memLoad m (Allocation.bitmap j) 64).getLsbD k = false) :
    let pa := ((BitVec.ofNat 64 j <<< 18) + 0x100000000) + BitVec.ofNat 64 (4096*k)
    PoolSpan w (kva pa) pa 4096 := by
  apply page_span (h.free hk clear) (by omega)
  rw [pool_size.2.1] at hj
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  change ((j % 2^64 * 2^18 % 2^64 + 0x100000000) % 2^64 + 4096*k % 2^64) % 2^64 = _
  omega

end Kernel.Proofs.Direct.FsRun
