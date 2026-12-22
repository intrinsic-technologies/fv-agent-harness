import Harness.Proofs.RamfsInit
import Harness.Proofs.RamfsReadWrite
import Harness.Proofs.RamfsPut

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86Proofs Harness.Proofs.KernelSupport.KernelRamModel
open Kernel.Spec Kernel.Spec.Platform Harness.Spec.Runtime
open Channel

namespace RamfsMut.BootFS
variable {m m' : Ram} {len : Word} {i : Slot} {j b : Nat}

theorem Initialized.owns (z : Initialized m len) :
    Ramfs.owns m i j b ↔ i = 2 ∧ j < nblks len ∧ b = j + 1 := by
  have count := z.bound.count
  have atKey (h : j < 2048) : Ramfs.blockNo m 2 j =
      if j < nblks len then j + 1 else 0 := by
    change (block m 2 j).toNat = _
    rw [keyBlock m j h,z.bound.entries j h]
    split
    · rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    · rfl
  constructor
  · rintro ⟨hj,nz,eq⟩
    have idx : i.val = 2 := by
      apply Classical.byContradiction
      intro ne
      change (block m i j).toNat = b at eq
      rw [z.others i ne j hj] at eq
      exact nz eq.symm
    have key : i = 2 := Fin.ext idx
    rw [key,atKey hj] at eq
    split at eq
    · rename_i h; exact ⟨key,h,eq.symm⟩
    · exact (nz eq.symm).elim
  · rintro ⟨rfl,hj,rfl⟩
    exact ⟨by omega,by omega,(atKey (by omega)).trans (ite_eq_left hj)⟩

theorem Initialized.invariants (z : Initialized m len)
    (sizes : ∀ i : Slot, i.val ≠ 2 → (lengthOf m i).toNat ≤ 8388608)
    (space : 8388608 ≤ (memLoad m 0x20d008 64).toNat) :
    Ramfs.RamfsInvariants m := by
  have count := z.bound.count
  have cap : 2048 ≤ Ramfs.capacity m ∧ Ramfs.capacity m ≤ 2^24 := by
    unfold Ramfs.capacity Ramfs.wordCount; omega
  have key : Ramfs.fileSize m 2 = keyBytes len := by
    change (lengthOf m 2).toNat = _
    rw [z.size,num_val _ (by unfold keyBytes; omega)]
  constructor
  · unfold Ramfs.hint Ramfs.wordCount; rw [z.hint]; change 0 < _; omega
  · intro i
    by_cases hi : i.val = 2
    · rw [show i = 2 from Fin.ext hi,key]; unfold keyBytes; omega
    exact sizes i hi
  · exact fun i _ => z.parents i
  · intro i j b h
    obtain ⟨rfl,lt,rfl⟩ := z.owns.mp h
    have gen : Ramfs.generation m 2 = 3 := (z.headers 2 (by decide)).1
    rw [key,gen]
    unfold nblks at lt
    refine ⟨by decide,by decide,by omega,?_⟩
    unfold nblks at count
    omega
  · intro i j u v b x y
    obtain ⟨rfl,_,a⟩ := z.owns.mp x
    obtain ⟨rfl,_,c⟩ := z.owns.mp y
    exact ⟨rfl,by omega⟩
  · intro b nz le
    change bitSet m (b-1) = true ↔ _
    rw [z.bound.bitmap (b-1) (by omega),decide_eq_true_eq]
    constructor
    · intro h
      exact ⟨2,b-1,z.owns.mpr ⟨rfl,h,by omega⟩⟩
    · rintro ⟨i,j,h⟩
      obtain ⟨_,lt,rfl⟩ := z.owns.mp h
      exact lt

end RamfsMut.BootFS

theorem Ramfs.RamfsInvariants.blockBounds {m : Ram} (inv : Ramfs.RamfsInvariants m)
    (i : Fin 256) : Channel.BlockBounds m i := by
  intro j hj
  have addr : inoBlock i j = Ramfs.inodeAt i + num (104 + 4*j) := by
    unfold inoBlock inoField Ramfs.inodeAt num
    rw [BitVec.ofNat_add]
  rw [addr]
  change Ramfs.blockNo m i j ≤ _
  by_cases z : Ramfs.blockNo m i j = 0
  · rw [z]; decide
  exact Nat.le_trans (inv.valid (i := i) (j := j) ⟨hj,z,rfl⟩).2.2.2
    (Nat.mul_le_mul_right 64 (Nat.min_le_right _ _))

end JobChannel.HTTPS.Agent.Low
