import X86Proofs.Step.Memory
import Kernel.Proofs.Memory
import Kernel.Proofs.ServiceOpen

namespace Kernel.Proofs.Direct.NetRun

open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

openEnaInternals

def rxEntry (pos : Nat) : Nat := enaRxSqBase + pos % 256 * 16

def rxStored (m : Ram) (pos id : Nat) : Ram :=
  let a := rxEntry pos
  let m := memStore m (BitVec.ofNat 64 (a + 0)) 0x800#16
  let m := memStore m (BitVec.ofNat 64 (a + 4)) (BitVec.ofNat 16 id)
  let m := memStore m (BitVec.ofNat 64 (a + 8)) (BitVec.ofNat 32 (enaRxBufBase + id * 2048))
  let m := memStore m (BitVec.ofNat 64 (a + 12)) 0#16
  memStore m (BitVec.ofNat 64 (a + 3)) (BitVec.ofNat 8 (0x3c + phase pos 256))

def rxBytes (m : Ram) (pos id : Nat) : ByteArray :=
  let pad := fun i => ramReadByte m (BitVec.ofNat 64 (rxEntry pos + i))
  let addr := BitVec.ofNat 32 (enaRxBufBase + id * 2048)
  let req := BitVec.ofNat 16 id
  let flags := BitVec.ofNat 8 (0x3c + phase pos 256)
  ⟨#[0,8,pad 2,storedByte flags 0,storedByte req 0,storedByte req 1,pad 6,pad 7,
    storedByte addr 0,storedByte addr 1,storedByte addr 2,storedByte addr 3,0,0,pad 14,pad 15]⟩

theorem rx_fields (m : Ram) (pos id : Nat) (hid : id < 32) :
    let d := rxBytes m pos id
    d.size = 16 ∧ field d 3 1 = 0x3c + phase pos 256 ∧ field d 0 2 = 2048 ∧
    field d 4 2 = id ∧ field d 8 6 = enaRxBufBase + id * 2048 := by
  refine ⟨rfl,?_,rfl,?_,?_⟩
  · change ((0x3c + phase pos 256) % 256) % 256 + 256 * 0 = _
    unfold phase
    omega
  · let v := BitVec.ofNat 16 id
    change (storedByte v 0).toNat + 256 * ((storedByte v 1).toNat + 256 * 0) = id
    simp only [storedByte,Nat.shiftRight_eq_div_pow]
    change (id % 65536 / 1) % 256 + 256 * (id % 65536 / 256 % 256 + 256 * 0) = id
    omega
  · let x := enaRxBufBase + id * 2048
    have bound : x < 4294967296 := by
      change 0x1610000 + id * 2048 < 4294967296
      omega
    let v := BitVec.ofNat 32 x
    change (storedByte v 0).toNat + 256 * ((storedByte v 1).toNat +
      256 * ((storedByte v 2).toNat + 256 * ((storedByte v 3).toNat + 256 * 0))) = x
    simp only [storedByte,Nat.shiftRight_eq_div_pow]
    change (x % 4294967296 / 1) % 256 +
      256 * (x % 4294967296 / 256 % 256 +
      256 * (x % 4294967296 / 65536 % 256 +
      256 * (x % 4294967296 / 16777216 % 256 + 256 * 0))) = x
    omega

theorem rx_bound (pos : Nat) :
    enaRxSqBase ≤ rxEntry pos ∧ rxEntry pos + 16 ≤ enaRxSqBase + enaRingPageSize := by
  unfold rxEntry enaRingPageSize
  omega

theorem descriptor_store (m : Ram) (a off i : Nat) {n : Nat} (v : BitVec n)
    (fit : a + 16 ≤ 2^64) (size : off + n / 8 ≤ 16) (hi : i < 16) :
    peek (memStore m (BitVec.ofNat 64 (a + off)) v) (BitVec.ofNat 64 (a + i)) =
      if off ≤ i ∧ i < off + n / 8 then some (storedByte v (i-off))
      else peek m (BitVec.ofNat 64 (a + i)) := by
  split
  · have he : BitVec.ofNat 64 (a+i) =
        BitVec.ofNat 64 (a+off) + BitVec.ofNat 64 (i-off) := by
      rw [← BitVec.ofNat_add,show a + off + (i-off) = a + i by omega]
    rw [he]
    exact memStore_getElem?_self_of_le _ _ _ (by omega) _ (by omega)
  · apply memStore_getElem?_of_ne
    intro j hj ne
    rw [← BitVec.ofNat_add,addr_eq,addr_nat (by omega),addr_nat (by omega)] at ne
    omega

theorem rx_bytes (m : Ram) (pos id : Nat)
    (back : ∀ i < 16, (peek m (BitVec.ofNat 64 (rxEntry pos + i))).isSome) :
    ∀ i < 16, peek (rxStored m pos id) (BitVec.ofNat 64 (rxEntry pos + i)) =
      some (rxBytes m pos id)[i]! := by
  have fit : rxEntry pos + 16 ≤ 2 ^ 64 :=
    Nat.le_trans (rx_bound pos).2 (by decide)
  have pad (i : Nat) (hi : i < 16) : peek m (BitVec.ofNat 64 (rxEntry pos + i)) =
      some (ramReadByte m (BitVec.ofNat 64 (rxEntry pos + i))) := by
    obtain ⟨v,h⟩ := Option.isSome_iff_exists.mp (back i hi)
    change peek m _ = some ((peek m _).getD 0)
    rw [h]
    rfl
  intro i hi
  unfold rxStored
  dsimp only
  rw [descriptor_store _ _ _ _ _ fit (by decide) hi,
    descriptor_store _ _ _ _ _ fit (by decide) hi,
    descriptor_store _ _ _ _ _ fit (by decide) hi,
    descriptor_store _ _ _ _ _ fit (by decide) hi,
    descriptor_store _ _ _ _ _ fit (by decide) hi,pad i hi]
  have cases16 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases cases16 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end Kernel.Proofs.Direct.NetRun
