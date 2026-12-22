import Kernel.Proofs.ProcessFilePoolDebit
import Kernel.Proofs.ProcessRunCleanup

namespace Kernel.Proofs.Direct.ProcessFilePool.Accounting
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe (openFile)
open Kernel.Proofs.KernelObjects.FdPipe.Linked (load_apart store_frame)
open Direct.ProcessRun (fieldAddr field_nat)
open SlotModel.FsRecovery.Close (Room ObjectArea same_file inode_ea)
open SlotModel.ProcessRun (DirectoryDone cwd dropCwd drop_frame outsideDrop exit_room
  HandlesDone close_frame)
open SlotModel.FaultDispatch (ExitStack)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {m n : Ram} {u words : Nat} {a : Addr} {i : Fin 16} {x y : View}

theorem cwdLow (f : Frame (fun p => p.toNat < 0x211d60) m n) (v : Fin 16) :
    cwd n v = cwd m v := by
  unfold cwd
  apply f.load
  unfold Inside
  rw [field_nat v (by decide)]
  exact ⟨by omega,by omega,fun _ _ _ => by omega⟩

theorem stateLow (f : Frame (fun p => p.toNat < 0x211d60) m n) (v : Fin 16) :
    memLoad n (fieldAddr v 688) 32 = memLoad m (fieldAddr v 688) 32 := by
  apply f.load
  unfold Inside
  rw [field_nat v (by decide)]
  exact ⟨by omega,by omega,fun _ _ _ => by omega⟩

theorem directory (hu : u < 256) (ha : ExitStack a) (small : (cwd x.ram i).toNat < 256)
    (done : DirectoryDone x i a words y) :
    Debit x.ram y.ram u (u = (cwd x.ram i).toNat) := by
  let t := memStore x.ram (fieldAddr i 724) 0#32
  have first : Same x.ram t u := by
    have := field_nat i (off := 724) (by decide)
    exact Same.off hu (store_frame x.ram (fieldAddr i 724) 0#32 (by omega)) (.inl (by omega))
  have addr : KernelObjects.Proc.inodeRefs (cwd x.ram i) =
      KernelObjects.FdPipe.Linked.inodeRefs (cwd x.ram i).toNat := inode_ea _
  have effect := done.effect
  have ram := done.ram
  unfold dropCwd at effect ram
  dsimp only at effect ram
  rw [addr] at effect ram
  have st : Room a 16 := by
    have old := exit_room ha
    unfold Room at old ⊢
    omega
  exact (inodeCall (m := t) hu small st 0x200fbd effect ram).before first

theorem directoryFields (ha : ExitStack a) (small : (cwd x.ram i).toNat < 256)
    (done : DirectoryDone x i a words y) :
    (∀ j, openFile y.ram j = openFile x.ram j) ∧
      (∀ v, cwd y.ram v = if v = i then 0 else cwd x.ram v) := by
  have room := exit_room ha
  have st := (Room.next (n := 72) room).inode (by decide)
  have := ha.lo
  have := ha.word
  have := st.prev
  have := i.isLt
  have effect := done.effect.frame small st
  have low : Frame (fun p => p.toNat < 0x211d60) (dropCwd x.ram i a) y.ram :=
    effect.mono fun _ hp => ⟨.inl (by omega),.inl (by omega)⟩
  have objects : Frame ObjectArea x.ram y.ram := by
    refine Frame.trans ((drop_frame room small).mono ?_) (effect.mono ?_)
    · intro q h
      unfold ObjectArea at h
      unfold outsideDrop Window
      omega
    intro q h
    unfold ObjectArea at h
    exact ⟨.inl (by omega),.inl (by omega)⟩
  refine ⟨same_file objects,?_⟩
  intro v
  rw [cwdLow low]
  by_cases eq : v = i
  · subst v
    rw [ite_eq_left rfl]
    have := KernelObjects.Proc.inodeRefs_toNat small
    have := field_nat i (off := 724) (by decide)
    change memLoad (dropCwd x.ram i a) (fieldAddr i 724) 32 = 0
    unfold dropCwd
    dsimp only
    rw [load_apart _ (by omega) (by omega) (by omega),
      load_apart _ (by omega) (by omega) (by omega)]
    exact memLoad_memStore_same _ _ _ (by decide) (by decide)
  rw [ite_eq_right eq]
  have ne : v.val ≠ i.val := fun same => eq (Fin.ext same)
  unfold cwd
  apply (drop_frame room small).load
  unfold Inside
  rw [field_nat v (by decide)]
  refine ⟨by omega,by omega,fun p lo hi => ?_⟩
  unfold outsideDrop Window
  omega

theorem directoryState (ha : ExitStack a) (small : (cwd x.ram i).toNat < 256)
    (done : DirectoryDone x i a words y) (v : Fin 16) :
    memLoad y.ram (fieldAddr v 688) 32 = memLoad x.ram (fieldAddr v 688) 32 := by
  have room := exit_room ha
  have st := (Room.next (n := 72) room).inode (by decide)
  have := ha.lo
  have := ha.word
  have := st.prev
  have low : Frame (fun p => p.toNat < 0x211d60) (dropCwd x.ram i a) y.ram :=
    (done.effect.frame small st).mono fun _ hp => ⟨.inl (by omega),.inl (by omega)⟩
  rw [stateLow low v]
  apply (drop_frame room small).load
  unfold Inside
  rw [field_nat v (by decide)]
  refine ⟨by omega,by omega,fun p lo hi => ?_⟩
  unfold outsideDrop Window
  omega

theorem handlesState {ret : Addr} (ha : ExitStack a) (done : HandlesDone x i a ret y) :
    memLoad y.ram (fieldAddr i 688) 32 = memLoad x.ram (fieldAddr i 688) 32 := by
  have st := Room.next (n := 72) (exit_room ha)
  have fr : Frame (Window (0x20d210 + 912*i.val) 776) x.ram y.ram := by
    refine Frame.trans ((close_frame ha x).mono ?_) ((done.effect.proc st).mono fun _ hp => ⟨i,hp⟩)
    intro p hp
    have := ha.lo
    have := ha.word
    unfold Window at hp ⊢
    omega
  apply fr.load
  unfold Inside Window
  rw [field_nat i (by decide)]
  exact ⟨by omega,by omega,fun _ _ _ => ⟨by omega,by omega⟩⟩

end Kernel.Proofs.Direct.ProcessFilePool.Accounting
