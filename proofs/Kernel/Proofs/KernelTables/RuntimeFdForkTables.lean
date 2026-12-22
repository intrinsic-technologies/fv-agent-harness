import Kernel.Proofs.KernelTables.RuntimeFdTables
import X86Proofs.Refine.Lemma.Store
import X86Proofs.Refine.Lemma.Frames

set_option autoImplicit false

namespace Kernel.Proofs.KernelObjects.FdPipe

open X86 X86.Machine X86.UserProcess X86Proofs
open X86Proofs.Refine Prelude Kernel.Proofs.SymbolRegions

def fdNumber (entry : BitVec 32) : BitVec 16 := entry.extractLsb' 0 16

namespace ForkTables

theorem ofileAddr_nat (i : Nat) (hi : i < 128) : (ofileAddr i).toNat = 0x211d60 + 24*i := by
  exact Nat.mod_eq_of_lt (by change 0x211d60 + 24*i < 2^64; omega)

theorem ofileAddr_next (i : Nat) : ofileAddr i + 24 = ofileAddr (i+1) := by
  simp only [ofileAddr, Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, BitVec.ofNat_add]
  rfl

theorem file_field_addr (i off : Nat) :
    BitVec.ofNat 64 ofilesRegion.start + BitVec.ofNat 64 (24*i+off) =
    ofileAddr i + BitVec.ofNat 64 off := by
  simp only [ofileAddr, BitVec.ofNat_add, BitVec.add_assoc]

theorem field_frame {m m' : Ram} {writes : List MemoryRegion} (frame : RamWriteFrame m m' writes)
    (r : MemoryRegion) (off bits : Nat) (low : r.start + off + bits/8 < 2^64)
    (sep : ∀ w ∈ writes, r.start + off + bits/8 ≤ w.start ∨ w.start+w.size ≤ r.start+off) :
    fieldNat m' r off bits = fieldNat m r off bits := by
  unfold fieldNat
  apply congrArg BitVec.toNat
  apply frame.memLoad_eq
  rw [← BitVec.ofNat_add]
  have num : (BitVec.ofNat 64 (r.start+off)).toNat = r.start+off := Nat.mod_eq_of_lt (by omega)
  exact ⟨by rw [num]; omega, by simpa only [num] using sep⟩

theorem slot_addr_nat (p : Fin 16) (j : Nat) (hj : j < 32) :
    (slotAddr (procAddr p) (BitVec.ofNat 64 j)).toNat = procsRegion.start + fdOffset p j := by
  have := p.isLt
  simp only [slotAddr, procAddr, fdOffset, procsRegion, BitVec.toNat_add, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  change (((((0x20d210 + 912*p.val) % 2^64 + ((j % 2^64)*4) % 2^64) % 2^64) + 776) % 2^64) = _
  omega

theorem slot_field_addr (p : Fin 16) (j : Fin 32) :
    BitVec.ofNat 64 procsRegion.start + BitVec.ofNat 64 (fdOffset p j.val) =
      slotAddr (procAddr p) (BitVec.ofNat 64 j.val) := by
  apply BitVec.eq_of_toNat_eq
  rw [slot_addr_nat _ _ j.isLt, ← BitVec.ofNat_add, BitVec.toNat_ofNat]
  have := p.isLt
  have := j.isLt
  apply Nat.mod_eq_of_lt
  simp only [procsRegion, fdOffset]; omega

theorem pointer_index (n : BitVec 16) (hn : 0 < n.toNat) :
    ofilePointer n = ofileAddr (n.toNat-1) := by
  unfold ofilePointer ofileAddr
  rw [BitVec.ofNat_add, BitVec.ofNat_mul, ← BitVec.ofNat_sub_ofNat_of_le n.toNat 1 (by decide : 1 < 2^64) hn]
  congr 2 <;> bv_omega

theorem narrower_load (m : Ram) (a : Word) :
    memLoad m a 16 = fdNumber (memLoad m a 32) := by
  unfold fdNumber
  have h := extractLsb'_memLoad m a (n := 32) 0 16 (by decide) (by decide) (by decide)
  change _ = memLoad m (a+0) 16 at h
  rw [show a + (0 : Word) = a from BitVec.add_zero _] at h
  exact h.symm

theorem singleton_store {m : Ram} (a : Word) (v : BitVec 32) (hl : a.toNat+4 ≤ 2^64) :
    RamWriteFrame m (memStore m a v) [⟨a.toNat,4⟩] :=
  (RamWriteFrame.refl _ _).memStore _ ⟨_, List.mem_cons_self, Nat.le_refl _, Nat.le_refl _, hl⟩

set_option maxRecDepth 4096 in
theorem store_slot_preserves (m : Ram) (c : Fin 16) (d : Fin 32) (v : BitVec 32)
    (valid : (fdNumber v).toNat ≤ 128) :
    PreservesTables m (memStore m (slotAddr (procAddr c) (BitVec.ofNat 64 d.val)) v) := by
  let a := slotAddr (procAddr c) (BitVec.ofNat 64 d.val)
  have num := slot_addr_nat c d.val d.isLt
  have lo : a.toNat = procsRegion.start + fdOffset c d.val := num
  have hc := c.isLt
  have hd := d.isLt
  have frame := singleton_store (m := m) a v (by rw [lo]; simp only [fdOffset, procsRegion]; omega)
  have files (j : Fin 128) : openFile (memStore m a v) j = openFile m j := by
    have := j.isLt
    dsimp only [openFile]
    congr 1 <;> apply field_frame frame <;> simp [lo, procsRegion, ofilesRegion, fdOffset] <;> omega
  have excl (n : Nat) (h : ExcludesAt n m) : ExcludesAt n (memStore m a v) := by
    intro j; rw [files]; exact h j
  refine ⟨fun h => ⟨fun r hr j hj => frame.present _ (h.present r hr j hj), ?_, ?_, ?_,
    fun n hn => excl n (h.fileExclusion n hn)⟩, fun n _ => excl n⟩
  · intro p fd
    have hp := p.isLt
    have hf := fd.isLt
    by_cases eq : fdOffset p fd.val = fdOffset c d.val
    · unfold slotNumber fieldNat
      change (memLoad _ (BitVec.ofNat 64 procsRegion.start + BitVec.ofNat 64 (fdOffset p fd.val)) 16).toNat ≤ 128
      rw [eq, slot_field_addr c d]
      rw [memLoad_memStore_within _ _ 16 0 (BitVec.add_zero _).symm (by decide) (by decide) (by decide)]
      exact valid
    · unfold slotNumber
      rw [field_frame frame]
      · exact h.slots p fd
      all_goals simp [lo, procsRegion, fdOffset] at eq ⊢ <;> omega
  · intro j; rw [files]; exact h.objects j
  · intro j
    have hj := j.isLt
    have eq : pipeHeader (memStore m a v) j = pipeHeader m j := by
      dsimp only [pipeHeader]
      congr 1 <;> apply field_frame frame <;> simp [lo, fdOffset, procsRegion, pipesRegion] <;> omega
    rw [eq]; exact h.pipes j

end ForkTables
end Kernel.Proofs.KernelObjects.FdPipe
