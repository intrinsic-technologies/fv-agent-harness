import Kernel.Proofs.KernelTables.RuntimeFdForkTables

set_option autoImplicit false

namespace Kernel.Proofs.KernelObjects.FdPipe.OpenArgs

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Refine Prelude
open Kernel.Proofs.SymbolRegions ForkTables

structure Args where
  kind : BitVec 32
  obj : BitVec 32
  flags : BitVec 32

def initOpenFile (fr : Args) (m : Ram) (a : Word) : Ram :=
  let m := memStore m a (1 : BitVec 32)
  let m := memStore m (a+4) fr.kind
  let m := memStore m (a+8) fr.obj
  let m := memStore m (a+12) fr.flags
  memStore m (a+16) (0 : Word)

theorem init_frame {fr : Args} {m : Ram} {a : Word}
    (low : a.toNat + 24 ≤ 2^32) :
    RamWriteFrame m (initOpenFile fr m a) [⟨a.toNat, 24⟩] := by
  have inside (j w : Nat) (h : j+w ≤ 24) :
      InRegions [⟨a.toNat,24⟩] (a + BitVec.ofNat 64 j) w := by
    refine ⟨_,List.mem_cons_self,?_⟩
    unfold InRegion
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (a := j) (by omega),Nat.mod_eq_of_lt (by omega)]
    dsimp only
    omega
  unfold initOpenFile
  apply RamWriteFrame.memStore _ _ (inside 16 8 (by decide))
  apply RamWriteFrame.memStore _ _ (inside 12 4 (by decide))
  apply RamWriteFrame.memStore _ _ (inside 8 4 (by decide))
  apply RamWriteFrame.memStore _ _ (inside 4 4 (by decide))
  apply (RamWriteFrame.refl _ _).memStore
  exact ⟨_, List.mem_cons_self, Nat.le_refl _, by change a.toNat + 4 ≤ a.toNat + 24; omega, by omega⟩

theorem init_fields (fr : Args) (m : Ram) (a : Word) :
    let m' := initOpenFile fr m a
    memLoad m' a 32 = 1 ∧ memLoad m' (a+4) 32 = fr.kind ∧
      memLoad m' (a+8) 32 = fr.obj := by
  dsimp only [initOpenFile]
  constructor <;> try constructor
  all_goals
    repeat' first
      | rw [memLoad_memStore_same _ _ _ (by decide) (by decide)]
      | rw [memLoad_memStore_of_rangeApart _ _ _ _ _ (RangeApart.of_offsets
          (x := a) (by first | rfl | exact (BitVec.add_zero _).symm)
          (by first | rfl | exact (BitVec.add_zero _).symm) (by decide))]

theorem openFile_init (fr : Args) (m : Ram) (i : Fin 128) :
    openFile (initOpenFile fr m (ofileAddr i.val)) i =
      ⟨1, (fr.kind).toNat, (fr.obj).toNat⟩ := by
  obtain ⟨h0, h4, h8⟩ := init_fields fr m (ofileAddr i.val)
  dsimp only [openFile, fieldNat]
  simp only [file_field_addr]
  change memLoad _ (ofileAddr i.val + BitVec.ofNat 64 4) 32 = _ at h4
  change memLoad _ (ofileAddr i.val + BitVec.ofNat 64 8) 32 = _ at h8
  rw [show ofileAddr i.val + BitVec.ofNat 64 0 = ofileAddr i.val from BitVec.add_zero _, h0, h4, h8]
  rfl

theorem init_preserves (fr : Args) (m : Ram) (i : Fin 128)
    (valid : ValidObject (fr.kind).toNat (fr.obj).toNat) :
    PreservesTables m (initOpenFile fr m (ofileAddr i.val)) := by
  have hi := i.isLt
  have num := ofileAddr_nat i.val hi
  have hw := init_frame (fr := fr) (m := m) (a := ofileAddr i.val) (by rw [num]; omega)
  let m' := initOpenFile fr m (ofileAddr i.val)
  have changed := openFile_init fr m i
  have other (j : Fin 128) (ne : j ≠ i) : openFile m' j = openFile m j := by
    have hj := j.isLt
    have diff : j.val ≠ i.val := fun eq => ne (Fin.ext eq)
    dsimp only [openFile]
    congr 1 <;> apply field_frame hw <;> simp [ofilesRegion, num] <;> omega
  have excl (n : Nat) (hn : ExcludedIndex n) : ExcludesAt n m → ExcludesAt n m' := by
    intro h j
    by_cases eq : j = i
    · subst j
      rw [changed]
      rcases valid with ⟨_, _, hobj⟩ | ⟨hk, _⟩
      · exact fun hk => hobj hk n hn
      · rcases hk with h | h <;> simp [h]
    · rw [other j eq]
      exact h j
  refine ⟨fun h => ⟨fun r hr j hj => hw.present _ (h.present r hr j hj), ?_, ?_, ?_, fun n hn => excl n hn (h.fileExclusion n hn)⟩, excl⟩
  · intro p fd
    have hp := p.isLt
    have hf := fd.isLt
    unfold slotNumber
    rw [field_frame hw]
    · exact h.slots p fd
    all_goals simp [procsRegion, num] <;> omega
  · intro j
    by_cases eq : j = i
    · subst j
      rw [changed]
      exact fun _ => valid
    · rw [other j eq]
      exact h.objects j
  · intro j
    have hj := j.isLt
    have eq : pipeHeader m' j = pipeHeader m j := by
      dsimp only [pipeHeader]
      congr 1 <;> apply field_frame hw <;> simp [pipesRegion, num] <;> omega
    rw [eq]
    exact h.pipes j

end Kernel.Proofs.KernelObjects.FdPipe.OpenArgs
