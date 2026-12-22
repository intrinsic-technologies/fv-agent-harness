import Kernel.Proofs.ProcessFileRegularLiveReleasePut
import Kernel.Proofs.ProcessFilesDomainDup

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

section Close
open SlotModel.FsRecovery.Close
variable {m n : Ram} {s bp bx r14 : Addr} {k words : Nat}
  {q : Fin 16} {d : Fin 32} {execOnly : Bool}

omit [Kernel.Proofs.NetworkConfig] in
theorem Parents.descriptor (old : Parents m) (q : Fin 16) (d : Fin 32) :
    Parents (SlotModel.FsRecovery.Close.clear m q d) := by
  have := Direct.FsRecovery.descriptor_nat q d
  exact old.outside (clear_frame m q d) (.inl (by omega))

omit [Kernel.Proofs.NetworkConfig] in
theorem Parents.cell (old : Parents m) (h : CellEffect m execOnly s bp q d words n)
    (st : Room s 48) : Parents n := by
  cases h with
  | kept => exact old
  | empty => exact old.descriptor q d
  | put _ _ effect =>
    have pushed := saveParents (old.descriptor q d) (st.inode (by decide)) (backPc execOnly)
    exact putParents pushed effect (Room.next (n := 40) st)

omit [Kernel.Proofs.NetworkConfig] in
theorem Parents.sweep (old : Parents m) (h : Sweep m execOnly s bp q words k n)
    (st : Room s 48) : Parents n := by
  induction h with
  | zero => exact old
  | step _ _ effect ih => exact ih.cell effect st

omit [Kernel.Proofs.NetworkConfig] in
theorem Parents.closeAll (old : Parents m)
    (h : SlotModel.FsRecovery.Close.Result m execOnly s bp r14 bx q words n)
    (st : Room s 72) : Parents n := by
  have high := saved_three_high st
  exact (old.outside (save3_frame st (by decide) m bp r14 bx)
    (.inr (by omega))).sweep h.sweep st.loop

omit [Kernel.Proofs.NetworkConfig] in
theorem Parents.close {x y : View} {dest : Addr} (old : Parents x.ram)
    (h : SlotModel.FsRecovery.SysClose.Exit x q s dest words y) (st : Room s 56) :
    Parents y.ram := by
  have effect := h.effect
  split at effect
  · have nested := SlotModel.FsRecovery.SysClose.nested st
    refine putParents ?_ effect.put nested
    exact (old.descriptor q _).outside (SlotModel.FsRecovery.SysClose.pair_frame st _ _)
      (.inr (Nat.le_trans (by decide) nested.1))
  rw [effect]
  exact old

theorem Parents.closeAt : AtResult Parents CloseAt := by
  intro w e sig b j i n ip t c _ _ ans old
  obtain ⟨_,_,_,src,_,_,x,_,_,_,fresh,hd,_,_,_,_,_,_,_,_,_,ex,_,vm⟩ := ans
  have entry : Parents x.ram := by
    refine Parents.replyFrame (i := i) ?_ old
    intro p hp
    rw [hd.mem]
    exact (fresh.afterPush.frame p hp.2).trans (src.frame p hp.1)
  exact (entry.close ex SlotModel.FsRecovery.SysClose.room).actual vm
end Close

section Dup
open SlotModel.FsRun.Dup2
open SlotModel.FsRun.Fcntl (slot_nat ref_nat file counted Valid)
open SlotModel.FsRecovery.Close (Room)
variable {x y z : View} {i : Fin 16} {m : Ram} {d : Addr} {words : Nat}

omit [Kernel.Proofs.NetworkConfig] in
theorem Parents.fdPut (old : Parents m) (small : d.toNat < 32)
    (a : BitVec 16) (b : BitVec 8) :
    Parents (SlotModel.FsRun.Fcntl.put m i d a b) := by
  apply old.metadata
  apply (put_outside small m a b).mono
  have addr := slot_nat i small
  intro q hp hit
  unfold FsRun.Metadata Window at hp
  unfold Window at hit
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Parents.acquire (old : Parents x.ram) (sp : x.regs[4] = 0x123ff18)
    (b : Body x y) (ok : Valid (file x.ram i x.regs[6])) :
    Parents (counted (SlotModel.FsRun.Dup2.frame (x.regs[4]-40) y) (file y.ram i y.regs[6])) := by
  have stack : SlotModel.FsRun.Fcntl.Stack x.regs[4] := by
    rw [sp]
    unfold SlotModel.FsRun.Fcntl.Stack
    decide
  obtain ⟨area,low⟩ := stackArea stack
  have valid : Valid (file y.ram i y.regs[6]) := by
    rw [file_body b]
    exact ok
  have := ref_nat valid
  have := valid.2
  rw [← b.ram] at old
  exact (old.outside (frame_wf area low y) (.inr (by omega))).outside
    (counted_wf _ valid) (.inl (by omega))

omit [Kernel.Proofs.NetworkConfig] in
theorem Parents.dup {tables : FdTables x.ram} (old : Parents x.ram)
    (sp : x.regs[4] = 0x123ff18) (post : Dup2Post x i 0x200cae words tables z) :
    Parents z.ram := by
  rcases post with ⟨_,back⟩ | ⟨y,b,e,_,_,_,_,_,ram⟩ |
    ⟨y,_,small,b,e,_,_,_,_,mid,put,ram⟩
  · rw [back.ram]
    exact old
  · obtain ⟨_,small,ok⟩ := notEarly e
    rw [ram,emptyRam]
    exact (old.acquire sp b ok).fdPut small _ _
  obtain ⟨_,_,ok⟩ := notEarly e
  have st : Room ((x.regs[4]-40)-8) 40 := by
    rw [sp]
    unfold Room
    decide
  have stack : Direct.FsRecovery.Inode.Stack (x.regs[4]-40) := by
    rw [sp]
    unfold Direct.FsRecovery.Inode.Stack
    decide
  have entry : Parents (callRam x y i) :=
    saveParents ((old.acquire sp b ok).fdPut (i := i) small 0 0) stack 0x202e90
  rw [ram]
  exact (putParents entry put st).fdPut small _ _

theorem Parents.dupAt : AtResult Parents DupAt := by
  intro w e sig b j i n ip t c _ _ ans old
  obtain ⟨_,_,_,src,_,h,_,_,_,_,_,fresh,hd,mt,_,_,_,_,_,_,_,_,post,_,_,vm⟩ := ans
  have sp : (view h).regs[4] = 0x123ff18 := by
    rw [mt.regs,hd.keep 4 (by decide) (by decide),fresh.spAt]
  have entry : Parents (view h).ram :=
    old.metadata ((DupAt.enter src fresh hd mt).mono fun _ hp => .inl hp)
  exact (entry.dup sp post).actual vm
end Dup

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
