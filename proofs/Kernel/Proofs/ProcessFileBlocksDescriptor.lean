import Kernel.Proofs.ProcessFileBlocksSweep
import Kernel.Proofs.ProcessFileBlocksReplies
import Kernel.Proofs.ProcessFilesDupPhysical

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
open X86.Machine X86Proofs X86Proofs.Refine
open Kernel.Proofs.KernelObjects.FdPipe
open SlotModel.FsRun.Dup2
open SlotModel.FsRun.Fcntl (slot_nat ref_nat file counted Valid)
open SlotModel.FsRecovery.Close (Room)
open FsRun (Metadata Records TableBytes poolWords)
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {x y z : View} {i : Fin 16} {m : Ram} {d : Addr}

private theorem fdPut (old : CheckedBlocks m) (small : d.toNat < 32)
    (a : BitVec 16) (b : BitVec 8) :
    CheckedBlocks (SlotModel.FsRun.Fcntl.put m i d a b) := by
  apply old.frame
  apply (put_outside small m a b).mono
  have := slot_nat i small
  intro q h win
  unfold Metadata Window at h
  unfold Window at win
  omega

private theorem acquire (old : CheckedBlocks x.ram) (sp : x.regs[4] = 0x123ff18)
    (b : Body x y) (ok : Valid (file x.ram i x.regs[6])) :
    CheckedBlocks (counted (frame (x.regs[4]-40) y) (file y.ram i y.regs[6])) := by
  have stack : SlotModel.FsRun.Fcntl.Stack x.regs[4] := by
    rw [sp]; unfold SlotModel.FsRun.Fcntl.Stack; decide
  obtain ⟨area,low⟩ := stackArea stack
  have valid : Valid (file y.ram i y.regs[6]) := by rw [file_body b]; exact ok
  have := ref_nat valid
  have := valid.2
  rw [← b.ram] at old
  exact (old.outside (frame_wf area low y) (.inr (by omega))).outside
    (counted_wf _ valid) (.inl (by omega))

theorem CheckedBlocks.dup {tables : FdTables x.ram}
    (old : CheckedBlocks x.ram) (sp : x.regs[4] = 0x123ff18)
    (post : Dup2Post x i 0x200cae poolWords tables z) : CheckedBlocks z.ram := by
  rcases post with ⟨_,back⟩ | ⟨y,b,e,_,_,_,_,_,ram⟩ |
    ⟨y,_,small,b,e,_,_,_,_,mid,put,ram⟩
  · rw [back.ram]
    exact old
  · obtain ⟨_,small,ok⟩ := notEarly e
    rw [ram,emptyRam]
    exact fdPut (acquire old sp b ok) small _ _
  obtain ⟨_,_,ok⟩ := notEarly e
  have s48 : ((x.regs[4]-40)-8).toNat = 0x123fee8 := by rw [sp]; rfl
  have st : Room ((x.regs[4]-40)-8) 40 := by unfold Room; rw [s48]; decide
  have entry : CheckedBlocks (callRam x y i) := by
    unfold callRam
    exact (fdPut (i := i) (acquire old sp b ok) small 0 0).outside
      (Linked.store_frame _ _ _ (by omega)) (.inr (by omega))
  rw [ram]
  exact fdPut (entry.put put st) small _ _

private theorem metaInput {p : Addr} (hp : Metadata p) : Inputs p :=
  Records.input (TableBytes.records (.inl hp))

variable [Kernel.Proofs.NetworkConfig]

theorem CheckedBlocks.closeAt : Regular.AtResult CheckedBlocks CloseAt := by
  intro w e sig b j i n ip t c _ _ ans old
  obtain ⟨_,_,_,src,_,_,x,y,_,_,fresh,hd,_,_,_,_,_,_,_,_,_,ex,_,vm⟩ := ans
  have entry : CheckedBlocks x.ram := by
    apply old.frame
    intro p hp
    rw [hd.mem]
    exact (fresh.afterPush.frame p (metaOut hp)).trans (src.frame p (metaInput hp))
  exact (entry.close ex SlotModel.FsRecovery.SysClose.room).frame
    (vm.mem.mono fun _ hp => metaInput hp)

theorem CheckedBlocks.dupAt : Regular.AtResult CheckedBlocks DupAt := by
  intro w e sig b j i n ip t c _ _ ans old
  obtain ⟨_,_,_,src,_,h,x,y,_,_,_,fresh,hd,mt,_,_,_,_,_,_,_,v,post,_,_,vm⟩ := ans
  have sp : (view h).regs[4] = 0x123ff18 := by
    rw [mt.regs,hd.keep 4 (by decide) (by decide),fresh.spAt]
  have entry : CheckedBlocks (view h).ram :=
    old.frame ((DupAt.enter src fresh hd mt).mono fun _ hp => .inl hp)
  exact (entry.dup sp post).frame (vm.mem.mono fun _ hp => metaInput hp)

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
