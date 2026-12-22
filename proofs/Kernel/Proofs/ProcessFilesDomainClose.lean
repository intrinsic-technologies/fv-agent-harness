import Kernel.Proofs.ProcessFilesDomainRelease
import Kernel.Proofs.ProcessFilesClosePhysical
import Kernel.Proofs.FsRecoveryCloseResult
import Kernel.Proofs.ProcessFileRegularResult

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open SlotModel.FsRecovery.Close
open Kernel.Proofs.KernelObjects.FdPipe.Linked
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {m n : Ram} {s bp bx r14 : Addr} {k words : Nat}
  {q : Fin 16} {d : Fin 32} {execOnly : Bool}

theorem Domain.descriptor (old : Domain m) (q : Fin 16) (d : Fin 32) :
    Domain (clear m q d) := by
  have := Direct.FsRecovery.descriptor_nat q d
  exact old.outside (clear_frame m q d) (.inl (by omega))

theorem Domain.cell (old : Domain m) (h : CellEffect m execOnly s bp q d words n)
    (st : Room s 48) : Domain n := by
  cases h with
  | kept => exact old
  | empty => exact old.descriptor q d
  | put _ _ effect =>
    have pushed := (old.descriptor q d).saved (st.inode (by decide)) (backPc execOnly)
    exact pushed.put effect (Room.next (n := 40) st)

theorem Domain.sweep (old : Domain m) (h : Sweep m execOnly s bp q words k n)
    (st : Room s 48) : Domain n := by
  induction h with
  | zero => exact old
  | step _ _ effect ih => exact ih.cell effect st

theorem Domain.closeAll (old : Domain m) (h : Result m execOnly s bp r14 bx q words n)
    (st : Room s 72) : Domain n := by
  have high := saved_three_high st
  exact (old.outside (save3_frame st (by decide) m bp r14 bx)
    (.inr (by omega))).sweep h.sweep st.loop

theorem Domain.close {x y : View} {dest : Addr} (old : Domain x.ram)
    (h : SlotModel.FsRecovery.SysClose.Exit x q s dest words y) (st : Room s 56) :
    Domain y.ram := by
  have effect := h.effect
  split at effect
  · have nested := SlotModel.FsRecovery.SysClose.nested st
    refine Domain.put ?_ effect.put nested
    exact (old.descriptor q _).outside (SlotModel.FsRecovery.SysClose.pair_frame st _ _)
      (.inr (Nat.le_trans (by decide) nested.1))
  rw [effect]
  exact old

theorem Domain.actual {x y : View} (old : Domain x.ram) (vm : Matches x y) : Domain y.ram :=
  old.frame (vm.mem.mono fun _ hp => FsRun.Records.input (FsRun.TableBytes.records (.inl hp)))

variable [Kernel.Proofs.NetworkConfig]

theorem Domain.closeAt : Regular.AtResult Domain CloseAt := by
  intro w e sig b j i n ip t c _ _ ans old
  obtain ⟨_,_,_,src,_,_,x,_,_,_,fresh,hd,_,_,_,_,_,_,_,_,_,ex,_,vm⟩ := ans
  have entry : Domain x.ram := by
    apply old.frame
    intro p hp
    rw [hd.mem]
    exact (fresh.afterPush.frame p (metaOut hp)).trans
      (src.frame p (FsRun.Records.input (FsRun.TableBytes.records (.inl hp))))
  exact (entry.close ex SlotModel.FsRecovery.SysClose.room).actual vm

end Kernel.Proofs.Direct.ProcessFiles
