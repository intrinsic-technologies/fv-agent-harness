import Kernel.Proofs.ProcessFilesListBatch
import Kernel.Proofs.ProcessFilesListSearch
import Kernel.Proofs.ProcessFilesListEmit
import Kernel.Proofs.ProcessFilesListTransition
import Kernel.Proofs.ProcessFilesDomain
import Kernel.Proofs.FsRecoveryForkTables
import Kernel.Proofs.SysCallDup2Bridge

namespace Kernel.Proofs.Direct.ProcessFiles.Listing
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe (openFile ofilePointer)
open SlotModel.FsRun.FamilyFiles
open SlotModel.SysSeek (ReadByte rowRead)
open SlotModel.DwordCompare.Write (position)
open SlotModel (KernelHandler KernelState)
open ProcessView.Files (Description Inode File offset)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x h : PlatformState} {i : Fin 16} {l : Nat} {o : Description} {u : Inode}
  {m : Ram}

theorem names (domain : Domain m) : Names m u := by
  intro pos v cand
  refine domain.named v cand.1 ?_ cand.2.2.1
  intro zero
  have lt := cand.2.2.2
  rw [zero] at lt
  exact Nat.not_lt_zero _ lt

variable [Kernel.Proofs.NetworkConfig]

theorem directory (rt : FsRun.RuntimeTables w x.cpu.external) (a : ScalarInput x h)
    (fd : DentsInput w e i h) :
    ∃ (o : Description) (u : Inode), ofilePointer (fstatNumber h i) = ofileAddr o.val ∧
      File x i x.cpu.GPR[7].toNat o u ∧ ofKind x.cpu.external o.val = 2 := by
  have lo := fd.valid.1
  have hi := fd.valid.2
  let o : Description := ⟨(fstatNumber h i).toNat-1,by omega⟩
  let d : Fin 32 := ⟨(view h).regs[6].toNat,fd.small⟩
  have ptr : ofilePointer (fstatNumber h i) = ofileAddr o.val := by
    apply BitVec.eq_of_toNat_eq
    rw [ofile_nat _ fd.valid,ofileAddr_toNat o.isLt]
  have same := a.tables.load (n := 16) ((FsRun.TableBytes.fd i d).sub 0 2 (by decide))
  rw [BitVec.add_zero,(FsRecovery.descriptor_reads _ _ _).1,
    (FsRecovery.descriptor_reads _ _ _).1] at same
  have number : (ramReadU16 x.cpu.external (Transport.fdAddr FsRun.lm i d)).toNat =
      o.val + 1 := by
    rw [← UInt16.toBitVec_inj.mp same]
    have value := SlotModel.FsRun.Dup2.slot_u16 h.cpu.external i fd.small
    exact value.trans (show (fstatNumber h i).toNat = (fstatNumber h i).toNat-1 + 1 by omega)
  have busy := rt.balanced.holds i d o number
  have tag : ofKind h.cpu.external o.val = 2 := by
    unfold ofKind
    rw [← ptr]; exact fd.dir
  have kind : ofKind x.cpu.external o.val = 2 :=
    (a.tables.load (n := 32) ((FsRun.TableBytes.file o).sub 4 4 (by decide))).symm.trans tag
  have used : (openFile x.cpu.external o).refs ≠ 0 := by
    rw [FsRecovery.file_refs]
    exact fun eq => busy (UInt32.toNat_inj.mp eq)
  have valid := rt.files.objects o used
  rw [FsRun.file_read] at valid
  change KernelObjects.FdPipe.ValidObject (ofKind x.cpu.external o.val).toNat
    (ofObj x.cpu.external o.val).toNat at valid
  rw [kind] at valid
  have bound : (ofObj x.cpu.external o.val).toNat < 256 := by
    rcases valid with f | p
    · exact f.2.1
    · exact Nat.lt_trans p.2 (by decide)
  let u : Inode := ⟨_,bound⟩
  refine ⟨o,u,ptr,⟨⟨d,congrArg BitVec.toNat a.fd,number,busy⟩,?_,?_⟩,kind⟩
  · have safe := ofileAddr_bounds o.isLt
    have addr : (ofileAddr o.val + 4).toNat = (ofileAddr o.val).toNat + 4 := addr_sum _ 4 (by omega)
    unfold ofKind at kind
    rw [PrepMap.load32 _ (by omega)] at kind
    exact List.mem_cons_of_mem _ (List.mem_singleton.mpr (UInt32.toBitVec_inj.mp kind))
  · have safe := ofileAddr_bounds o.isLt
    have addr : (ofileAddr o.val + 8).toNat = (ofileAddr o.val).toNat + 8 := addr_sum _ 8 (by omega)
    change _ = (memLoad x.cpu.external (ofileAddr o.val + 8) 32).toNat
    rw [PrepMap.load32 _ (by omega)]
    rfl

theorem directoryPlan (fd : DentsInput w e i h) (handler : KernelHandler w e sig)
    (pc : (view h).pc = 0x2043b0) (kc : KernelState h) (hm : restricted w h.cpu.external)
    (a : ScalarInput x h) (records : Frame ReadByte x.cpu.external h.cpu.external)
    (ptr : ofilePointer (fstatNumber h i) = ofileAddr o.val)
    (held : File x i x.cpu.GPR[7].toNat o u) (domain : Domain x.cpu.external) :
    ∃ cost, 0 < cost ∧ Plan w e sig b cost l h
      (Packed w e sig b (fstatNumber h i) l h x.cpu.external u
        (offset x.cpu.external o) (min x.cpu.GPR[2].toNat 4096 / 72)) := by
  have beginPlan := enter (b := b) (l := l) fd handler pc kc
  suffices ∃ cost, Plan w e sig b (51 + cost) l h
      (Packed w e sig b (fstatNumber h i) l h x.cpu.external u
        (offset x.cpu.external o) (min x.cpu.GPR[2].toNat 4096 / 72)) by
    obtain ⟨cost,path⟩ := this
    exact ⟨51+cost,by omega,path⟩
  apply RunGuardCold.Cost.bindVariable beginPlan
  rintro k c ⟨seg,start⟩
  have fr := records.trans (reads start.loop.base.frame)
  have cap := start.capacity
  rw [a.len] at cap
  have dir : (view c).regs[14].toNat = u.val := by
    rw [start.directory,ptr,BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by omega)]
    have obj : ofObj (view c).ram o.val = ofObj x.cpu.external o.val := rowRead fr o 8 32 (by decide)
    exact (congrArg BitVec.toNat obj).trans (object_at held)
  have cursor : (view c).regs[12].toNat = offset x.cpu.external o := by
    rw [start.cursor,ptr]
    exact positionAt fr o
  refine batch search emit (names domain) fd handler hm
    (records.mono fun _ hp => .inl (.inl hp)) seg start.loop cap dir
    (bytes := []) rfl ?_ ?_
  · intro t ht; exact False.elim (Nat.not_lt_zero _ ht)
  · rw [cursor,Nat.sub_zero]
    intro tail last rest
    exact rest

end Kernel.Proofs.Direct.ProcessFiles.Listing
