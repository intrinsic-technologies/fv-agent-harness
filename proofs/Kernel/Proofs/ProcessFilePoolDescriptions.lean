import Kernel.Proofs.ProcessFilePoolReleaseSpec
import Kernel.Proofs.FsRecoverySysCloseRetains
import Kernel.Proofs.FsRunFileFields

namespace Kernel.Proofs.Direct.ProcessFilePool

open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.KernelObjects.FdPipe (openFile)
open SlotModel.FsRecovery.Close (Survivors file_fields)
open Transport (fdAddr openFileAddr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s : TraceStates} {i j k : Nat} {m n r : Ram}

def Indices (m n : Ram) : Prop :=
  ∀ f : Fin 32, ramReadU16 n (fdAddr link 1 f) = ramReadU16 m (fdAddr link 1 f)

theorem Indices.trans (a : Indices m n) (b : Indices n r) : Indices m r :=
  fun f => (b f).trans (a f)

theorem Indices.ofFiles (fr : Frame Registry.fileBytes m n) : Indices m n := by
  intro f
  rw [FsRun.fd_low,FsRun.fd_low,(FsRun.SameChannels.of_files fr).fd]

structure ReleasePath (s : TraceStates) (i j : Nat) : Prop where
  index : ∀ l, i ≤ l → l ≤ j → Indices (s i).cpu.external (s l).cpu.external
  rows : ∀ l, i ≤ l → l ≤ j → Survivors (s l).cpu.external (s j).cpu.external

theorem ReleasePath.descriptions (path : ReleasePath s i j) (ij : i ≤ j)
    (bal : FsRun.Balanced (s j).cpu.external) : Descriptions s i j := by
  intro fd o u held l lo hi
  obtain ⟨⟨f,eq,idx,_⟩,tag,obj⟩ := held
  have endIndex := (congrArg UInt16.toNat (path.index j ij (Nat.le_refl j) f)).trans idx
  have live := FsRun.active_refs bal (i := 1) (fd := f) (j := o)
    (by rw [FsRun.slot_read]; exact endIndex)
  obtain ⟨_,startTag,startObj⟩ := path.rows i (Nat.le_refl i) ij o live
  obtain ⟨busy,hereTag,hereObj⟩ := path.rows l lo hi o live
  obtain ⟨initialK,initialO⟩ := file_fields (s i).cpu.external o (idx := o.val+1) rfl
  obtain ⟨currentK,currentO⟩ := file_fields (s l).cpu.external o (idx := o.val+1) rfl
  have kt := currentK.symm.trans (hereTag.symm.trans (startTag.trans initialK))
  have ot := currentO.symm.trans (hereObj.symm.trans (startObj.trans initialO))
  unfold FsRun.fileKind at kt
  unfold FsRun.object at ot
  rw [Nat.add_sub_cancel] at kt ot
  rw [FsRecovery.file_refs] at busy
  have kind : ramReadU32 (s l).cpu.external (openFileAddr link o.val + 4) =
      ramReadU32 (s i).cpu.external (openFileAddr link o.val + 4) :=
    UInt32.toNat_inj.mp kt
  exact ⟨⟨f,eq,(congrArg UInt16.toNat (path.index l lo hi f)).trans idx,
    fun zero => busy (congrArg UInt32.toNat zero)⟩,kind.symm ▸ tag,ot.trans obj⟩

end Kernel.Proofs.Direct.ProcessFilePool
