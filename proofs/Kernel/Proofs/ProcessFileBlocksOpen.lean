import Kernel.Proofs.ProcessFileBlocksMkdir
import Kernel.Proofs.ProcessFileBlocksClear
import Kernel.Proofs.ProcessFilesOpenEffectOrigin
import Kernel.Proofs.ProcessFilesOpenEffectTail

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
open X86.Machine X86Proofs X86Proofs.Refine
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe.Linked (store_frame)
open Direct.FsRun (Metadata TableBytes Records poolWords pool_size)
open Direct.FsRun.Paths (OtherRecords)
open SlotModel.FsRun.Open
open SlotModel.FsRun.SysOpen (frameOfWrites ofileNat openWrites splitStores)
open SlotModel.FsRun.SysOpen.Effect (Creation)
open SlotModel.FsRun.FamilyFiles (Scratch)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {x y z : View} {p : Fin 16} {d : Fin 32} {i k : Nat} {rs : Direct.ProcessRun.Regs}

theorem CheckedBlocks.openCreated (old : CheckedBlocks y.ram) (made : Creation p i y z) :
    CheckedBlocks z.ram := by
  obtain ⟨_,m,u,n,_,_,_,_,_,low,cl,names,_,ram⟩ := made.allocation
  have hi := made.bound
  have first : CheckedBlocks m := by
    refine CheckedBlocks.framed ?_ old
    refine low.mono ?_
    intro q hq hit
    unfold Records at hq
    unfold Window at hit
    omega
  have writes := openWrites hi names
  have other : Frame (OtherRecords i) m n := by
    refine (cl.frame.mono ?_).trans (writes.mono ?_)
    · intro q hq
      refine ⟨Records.input hq.1,?_,hq.2.1⟩
      have := hq.1.2
      unfold Window
      omega
    · intro q hq
      unfold OtherRecords Window at hq
      unfold SlotModel.FsRun.Paths.mkdirUntouched Window
      omega
  have empty := first.create hi other (cl.zeros hi writes).2
  rw [ram]
  exact empty.outside (store_frame n 0x123fee4 ((bump i).setWidth 32) (by decide))
    (.inr (by decide))

private theorem assigned (old : CheckedBlocks x.ram) (hi : i < 256) (hk : k < 128)
    (alloc : Mode.After x i (some k) y) : CheckedBlocks y.ram := by
  have kept := OpenResult.assigned hi hk alloc
  have bitmap : Frame (Window 0x429300 0x200000) x.ram y.ram := by
    refine frameOfWrites (alloc.frame hi) ?_
    intro q hq w hw
    have := inodeAddr_bounds hi
    unfold Window at hq
    simp only [Mode.writes,Ofile.changes,List.cons_append,List.nil_append,
      List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only; rw [ofileNat hk]; omega
    · dsimp only; omega
  apply old.retain
  · intro a l ha hl _
    exact ⟨((kept a ha).block hl).symm,(kept a ha 8 64 (by decide)).symm⟩
  · intro a l _ _ _ lt used
    have := bitmapAddr_bounds (w := ((inoBlk x.ram a l).toNat-1)/64)
      (by have := pool_size.2.2; omega)
    have eq : bitmapWord y.ram (((inoBlk x.ram a l).toNat-1)/64) =
        bitmapWord x.ram (((inoBlk x.ram a l).toNat-1)/64) := by
      apply bitmap.load
      exact ⟨by omega,by omega,fun _ _ _ => by unfold Window; omega⟩
    unfold BlkUsed
    rw [eq]
    exact used

private theorem exhausted (old : CheckedBlocks x.ram) (hi : i < 256)
    (alloc : Mode.After x i none y) : CheckedBlocks y.ram := by
  refine CheckedBlocks.framed ?_ old
  refine frameOfWrites (alloc.frame hi) ?_
  intro q hq w hw
  unfold Records at hq
  simp only [Mode.writes,Ofile.changes,List.cons_append,List.nil_append,
    List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl <;> dsimp only <;> omega

theorem CheckedBlocks.openOutcome (old : CheckedBlocks x.ram) (hi : i < 256)
    (post : Mode.Outcome rs x poolWords i p d z) : CheckedBlocks z.ram := by
  cases post with
  | ok _ success =>
    obtain ⟨y,alloc,hk,u,ready,last⟩ := success
    have first := assigned old hi hk alloc
    have routed : CheckedBlocks u.ram := by
      have eff := ready.effects
      split at eff
      · have push := first.outside (pushed_frame y.ram 0x203ea9) (.inr (by decide))
        exact push.truncate hi eff
      rw [eff]
      exact first
    rw [last.ram]
    have := Direct.FsRecovery.descriptor_nat p d
    exact routed.outside (Publish.frame u.ram p d _ _) (.inl (by omega))
  | full _ _ failed =>
    obtain ⟨_,alloc,ret⟩ := failed
    rw [ret.ram]
    exact exhausted old hi alloc
  | undo _ _ failed =>
    obtain ⟨t,_,alloc,roll,ret⟩ := failed
    have enter : CheckedBlocks (Rollback.entry t.ram i) :=
      ((exhausted old hi alloc).unlink hi).outside (pushed_frame _ 0x203eea) (.inr (by decide))
    rw [ret.ram]
    exact enter.release hi Ofile.stack roll.effects roll.ram

variable [Kernel.Proofs.NetworkConfig]

theorem CheckedBlocks.openAt : Regular.AtResult CheckedBlocks OpenResult.AtReturn := by
  intro w e sig b j p n ip t c _ _ stop old
  obtain ⟨_,_,_,_,arr,_,z,v,res,_,ret,vm⟩ := stop
  have resolved := old.frame (OpenResult.records arr res)
  refine CheckedBlocks.frame (m := v.ram) ?_
    (vm.mem.mono fun _ hp => Records.input (TableBytes.records (.inl hp)))
  rcases ret with err | ⟨y,u,i,d,hs,_,hi,cause,post⟩
  · refine CheckedBlocks.framed (err.ram.mono ?_) resolved
    intro q hq
    unfold Records at hq
    unfold Scratch Window
    omega
  have atSplit : CheckedBlocks y.ram := by
    refine CheckedBlocks.framed ((splitStores hs).mono ?_) resolved
    intro q hq hit
    unfold Records at hq
    unfold Window at hit
    omega
  refine CheckedBlocks.openOutcome ?_ hi post
  rcases cause with ⟨_,present⟩ | ⟨_,made⟩
  · rw [present.tail.ram]
    exact atSplit
  exact atSplit.openCreated made

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
