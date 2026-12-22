import Kernel.Proofs.ProcessFilePoolStores
import Kernel.Proofs.FsRecoveryForkTables

namespace Kernel.Proofs.Direct.ProcessFilePool.Fork
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open SlotModel.FsRecovery.Close (file_fields)
open Transport (openFileAddr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def Room (m : Ram) (cost : Nat) : Prop :=
  ∀ j : Fin 128, (openFile m j).refs + cost < 2^32

structure Growth (m n : Ram) : Prop where
  slots : Indices m n
  kind : ∀ j, (openFile n j).kind = (openFile m j).kind
  obj : ∀ j, (openFile n j).obj = (openFile m j).obj
  count : ∀ j, (openFile m j).refs + 1 < 2^32 →
    (openFile m j).refs ≤ (openFile n j).refs ∧ (openFile n j).refs ≤ (openFile m j).refs + 1

namespace Growth
variable {m n : Ram} {a b : PlatformState} {x y : View} {cost : Nat}

theorem ofHeaders (fr : Frame Headers m n) : Growth m n := by
  refine ⟨(Headers.step fr).slots,?_,?_,?_⟩
  · intro j
    rw [Headers.same fr j]
  · intro j
    rw [Headers.same fr j]
  intro j _
  rw [Headers.same fr j]
  exact ⟨Nat.le_refl _,Nat.le_succ _⟩

theorem matched (hit : Growth x.ram y.ram) (src : Matches x (view a))
    (dst : Matches y (view b)) : Growth a.cpu.external b.cpu.external := by
  have inH : ∀ p, Headers p → Inputs p :=
    fun _ h => Registry.PC.Journal.kept_input (.inr (Headers.files h))
  have left : Frame Headers x.ram a.cpu.external := fun p h => src.mem p (inH p h)
  have right : Frame Headers y.ram b.cpu.external := fun p h => dst.mem p (inH p h)
  refine ⟨?_,?_,?_,?_⟩
  · intro f
    exact ((Headers.step right).slots f).trans ((hit.slots f).trans ((Headers.step left).slots f).symm)
  · intro j
    rw [Headers.same left j,Headers.same right j,hit.kind]
  · intro j
    rw [Headers.same left j,Headers.same right j,hit.obj]
  intro j
  rw [Headers.same left j,Headers.same right j]
  exact hit.count j

theorem room (h : Growth m n) (lo : Room m (cost+1)) : Room n cost := by
  intro j
  have := lo j
  have := (h.count j (by omega)).2
  omega

theorem file (h : Growth a.cpu.external b.cpu.external) (lo : Room a.cpu.external (cost+1))
    {fd : Nat} {o : Files.Description} {u : Files.Inode} (held : Files.File a 1 fd o u) :
    Files.File b 1 fd o u := by
  obtain ⟨⟨f,eq,idx,refs⟩,tag,obj⟩ := held
  have := lo o
  have count := (h.count o (by omega)).1
  rw [FsRecovery.file_refs,FsRecovery.file_refs] at count
  obtain ⟨ak,ao⟩ := file_fields a.cpu.external o (idx := o.val+1) rfl
  obtain ⟨bk,bo⟩ := file_fields b.cpu.external o (idx := o.val+1) rfl
  have kt := bk.symm.trans ((h.kind o).trans ak)
  have ot := bo.symm.trans ((h.obj o).trans ao)
  unfold FsRun.fileKind at kt
  unfold FsRun.object at ot
  rw [Nat.add_sub_cancel] at kt ot
  have kind : ramReadU32 b.cpu.external (openFileAddr link o.val + 4) =
      ramReadU32 a.cpu.external (openFileAddr link o.val + 4) := UInt32.toNat_inj.mp kt
  refine ⟨⟨f,eq,(congrArg UInt16.toNat (h.slots f)).trans idx,?_⟩,kind.symm ▸ tag,ot.trans obj⟩
  intro zero
  rw [zero] at count
  exact refs (UInt32.toNat_inj.mp (Nat.eq_zero_of_le_zero count))

theorem bump (m : Ram) (j : Fin 128) : Growth m (FsRecovery.bump m (j.val+1)) := by
  rw [FsRecovery.bump,ite_eq_right (Nat.succ_ne_zero j.val),Nat.add_sub_cancel,← FsRecovery.linked_ref]
  let v := memLoad m (fileField j 0) 32 + 1
  have apart (k : Fin 128) (off : Nat) (small : off ≤ 8) (sep : j ≠ k ∨ 4 ≤ off) :
      memLoad (memStore m (fileField j 0) v) (fileField k off) 32 = memLoad m (fileField k off) 32 := by
    have := fileField_toNat (i := j.val) (off := 0) (by omega)
    have := fileField_toNat (i := k.val) (off := off) (by omega)
    have dist : j.val ≠ k.val ∨ 4 ≤ off := sep.imp_left fun ne eq => ne (Fin.ext eq)
    exact load_apart _ (by omega) (by omega) (by omega)
  refine ⟨ReleaseStep.fileStore m j 0 (by decide) v,?_,?_,?_⟩
  · intro k
    rw [openFile_eq,openFile_eq,apart k 4 (by decide) (.inr (by decide))]
  · intro k
    rw [openFile_eq,openFile_eq,apart k 8 (by decide) (.inr (by decide))]
  intro k
  rw [openFile_eq,openFile_eq]
  by_cases eq : j = k
  · subst k
    rw [memLoad_memStore_same _ _ _ (by decide) (by decide)]
    change (memLoad m (fileField j 0) 32).toNat + 1 < 2^32 →
      (memLoad m (fileField j 0) 32).toNat ≤ v.toNat ∧
        v.toNat ≤ (memLoad m (fileField j 0) 32).toNat + 1
    intro bound
    have hv : v.toNat = (memLoad m (fileField j 0) 32).toNat + 1 := by
      unfold v
      rw [BitVec.toNat_add]
      exact Nat.mod_eq_of_lt bound
    rw [hv]
    exact ⟨Nat.le_succ _,Nat.le_refl _⟩
  rw [apart k 0 (by decide) (.inl eq)]
  exact fun _ => ⟨Nat.le_refl _,Nat.le_succ _⟩

end Growth
end Kernel.Proofs.Direct.ProcessFilePool.Fork
