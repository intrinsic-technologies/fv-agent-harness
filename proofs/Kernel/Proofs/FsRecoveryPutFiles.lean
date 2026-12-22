import Kernel.Proofs.FsRecoveryPut

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
set_option autoImplicit false
set_option maxHeartbeats 330000
set_option maxRecDepth 8192

variable {m n : Ram} {words : Nat} {s bp bx : Addr} {j k : Fin 128}

def PutFixed (s : Addr) (j : Fin 128) (a : Addr) :=
  (a.toNat + 40 < s.toNat ∨ s.toNat ≤ a.toNat) ∧
  (a.toNat < 0x211d60 + 24*j.val ∨ 0x211d60 + 24*j.val + 8 ≤ a.toNat) ∧
  (a.toNat < 0x222ae0 ∨ 0x629300 ≤ a.toNat) ∧
  ∀ p : Fin 16, a.toNat < 0x212960 + 4120*p.val ∨ 0x212960 + 4120*p.val + 20 ≤ a.toNat

theorem untag_frame (m : Ram) (j : Fin 128) :
    RamWriteFrame m (untag m j) [⟨(fileField j 4).toNat,4⟩] := by
  have := fileField_toNat (i := j.val) (off := 4) (by omega)
  exact store_frame _ _ _ (by omega)

theorem PutEffect.frame (h : PutEffect m s bp bx j words n) (st : Room s 40) :
    Frame (PutFixed s j) m n := by
  intro a ha
  obtain ⟨stack,files,rest⟩ := ha
  have f0 := fileField_toNat (i := j.val) (off := 0) (by omega)
  have f4 := fileField_toNat (i := j.val) (off := 4) (by omega)
  have dec : peek (decremented m j) a = peek m a := by
    apply (dec_frame m j).outside
    simp only [outside_cons,outside_nil]
    omega
  cases h with
  | shared _ _ eq => rw [eq]; exact dec
  | last _ mid rel eq =>
    have := st.three (by decide)
    have saves : peek (pushed m s bp bx j) a = peek (decremented m j) a := by
      apply (save3_frame st (by decide) _ _ _ _).outside
      simp only [outside_cons,outside_nil]
      omega
    have same := rel.frame st.after3 a ⟨by omega,rest⟩
    rw [eq,← dec,← saves,← same]
    apply (untag_frame mid j).outside
    simp only [outside_cons,outside_nil]
    omega

theorem PutEffect.low (h : PutEffect m s bp bx j words n) (st : Room s 40) :
    Frame (fun a => a.toNat < 0x211d60) m n := by
  apply (h.frame st).mono
  intro a ha
  unfold Room at st
  exact ⟨.inl (by omega),.inl (by omega),.inl (by omega),fun _ => .inl (by omega)⟩

theorem PutEffect.other (h : PutEffect m s bp bx j words n) (st : Room s 40)
    (ne : k ≠ j) : openFile n k = openFile m k := by
  have diff : k.val ≠ j.val := fun e => ne (Fin.ext e)
  have field (off : Nat) (ho : off ≤ 8) :
      memLoad n (fileField k off) 32 = memLoad m (fileField k off) 32 := by
    apply (h.frame st).load
    have := fileField_toNat (i := k.val) (off := off) (by omega)
    unfold Room at st
    refine ⟨by omega,by omega,fun a lo hi => ?_⟩
    exact ⟨.inl (by omega),by omega,.inl (by omega),fun _ => .inl (by omega)⟩
  rw [openFile_eq,openFile_eq,field 0 (by decide),field 4 (by decide),field 8 (by decide)]

theorem dec_count (m : Ram) (j : Fin 128) :
    memLoad (decremented m j) (fileField j 0) 32 = refs m j - 1 :=
  memLoad_memStore_same _ _ _ (by decide) (by decide)

theorem last_count (st : Room s 40) (rel : LastEffect m s bp bx j words n) :
    memLoad n (fileField j 0) 32 = refs m j - 1 := by
  have a := fileField_toNat (i := j.val) (off := 0) (by omega)
  have room := st.after3
  have same : memLoad n (fileField j 0) 32 = memLoad (pushed m s bp bx j) (fileField j 0) 32 := by
    apply (rel.frame room).load
    unfold Room at room
    refine ⟨by omega,by omega,fun b lo hi => ?_⟩
    exact ⟨.inl (by omega),.inl (by omega),fun _ => .inl (by omega)⟩
  rw [same,pushed,save3_load st (by decide) (by omega),dec_count]

theorem PutEffect.count (h : PutEffect m s bp bx j words n) (st : Room s 40) :
    memLoad n (fileField j 0) 32 = refs m j - 1 := by
  cases h with
  | shared _ _ eq => rw [eq,dec_count]
  | last _ _ rel eq =>
    have := fileField_toNat (i := j.val) (off := 0) (by omega)
    have := fileField_toNat (i := j.val) (off := 4) (by omega)
    rw [eq,untag,load_apart _ (by omega) (by omega) (by omega),last_count st rel]

theorem PutEffect.live (h : PutEffect m s bp bx j words n) : (openFile m j).refs ≠ 0 := by
  cases h with
  | shared live _ _ => exact live
  | last one _ _ _ => change (refs m j).toNat ≠ 0; rw [one]; decide

theorem PutEffect.references (h : PutEffect m s bp bx j words n) (st : Room s 40) :
    (openFile n j).refs + 1 = (openFile m j).refs := by
  have live : (refs m j).toNat ≠ 0 := h.live
  change (memLoad n (fileField j 0) 32).toNat + 1 = (refs m j).toNat
  rw [h.count st,BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ _; omega))]
  change (refs m j).toNat - 1 + 1 = _
  omega

theorem PutEffect.survivor (h : PutEffect m s bp bx j words n) (st : Room s 40)
    (live : (openFile n k).refs ≠ 0) :
    (openFile m k).refs ≠ 0 ∧ (openFile n k).kind = (openFile m k).kind ∧
    (openFile n k).obj = (openFile m k).obj := by
  by_cases ne : k ≠ j
  · rw [h.other st ne] at live ⊢
    exact ⟨live,rfl,rfl⟩
  have eq : k = j := by omega
  subst k
  refine ⟨h.live,?_⟩
  have step := h.references st
  cases h with
  | shared _ _ eq =>
    have field (off : Nat) (lo : 4 ≤ off) (hi : off ≤ 8) :
        memLoad n (fileField j off) 32 = memLoad m (fileField j off) 32 := by
      have := fileField_toNat (i := j.val) (off := 0) (by omega)
      have := fileField_toNat (i := j.val) (off := off) (by omega)
      rw [eq]
      exact load_apart _ (by omega) (by omega) (by omega)
    rw [openFile_eq,openFile_eq,field 4 (by decide) (by decide),field 8 (by decide) (by decide)]
    exact ⟨rfl,rfl⟩
  | last one _ _ _ =>
    have old : (openFile m j).refs = 1 := congrArg BitVec.toNat one
    omega

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
