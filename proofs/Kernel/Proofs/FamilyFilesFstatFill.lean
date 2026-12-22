import Kernel.Proofs.FamilyFilesFstatEntry
import Kernel.Proofs.FamilyFilesStatStages
import Kernel.Proofs.NicAdminMacFillRxCheck
import Kernel.Proofs.ColdGuardSlotFcntlAlias

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe (ofilePointer slotNumber openFile)
open Kernel.Proofs.Direct.FsRun (RuntimeTables)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {i : Fin 16} {rs : Direct.ProcessRun.Regs}
    {m t : Ram} {n : BitVec 16} {x y z : View} {fd : Addr}

theorem fstatObject (tables : RuntimeTables w m) (small : fd.toNat < 32)
    (valid : Fcntl.Valid (Fcntl.file m i fd)) :
    (memLoad m (ofilePointer (Fcntl.file m i fd) + 8) 32).toNat < 256 := by
  have lo := valid.1
  have hi := valid.2
  let j : Fin 128 := ⟨(Fcntl.file m i fd).toNat - 1,by omega⟩
  have slot : slotNumber m i (Fcntl.index fd small) = j.val+1 := by
    rw [Direct.FsRun.slot_read,Fcntl.number_at _ _ small]
    change (Fcntl.file m i fd).toNat = (Fcntl.file m i fd).toNat - 1 + 1
    omega
  have obj := Direct.FsRun.active_object tables.files tables.balanced slot
  have bound : (openFile m j).obj < 256 := by
    rcases obj with ⟨_,b,_⟩ | ⟨_,b⟩
    · exact b
    · omega
  have addr : ofilePointer (Fcntl.file m i fd) = openFileAddr Direct.FsRun.lm j.val := by
    apply BitVec.eq_of_toNat_eq
    rw [ofile_nat _ valid,Direct.FsRun.file_nat j.isLt]
  rw [addr]
  rw [Direct.FsRun.file_read] at bound
  exact bound

theorem ofile8Area (valid : Fcntl.Valid n) :
    Inside Direct.FsRun.Records (ofilePointer n + 8) 4 := by
  have base := ofile_nat n valid
  have lim := valid.2
  have pos : (ofilePointer n + 8).toNat = 0x211d68 + 24 * (n.toNat - 1) := by bv_omega
  exact ⟨by omega,by omega,fun _ _ _ => by unfold Direct.FsRun.Records; omega⟩

theorem fstatFrame (fr : Frame copy32Keep (fstatStack rs m) t) :
    Frame (fun p => Inputs p ∧ ¬ Scratch p) m t :=
  ((fstatSpills rs m).mono fun _ hp => hp.2).trans (copiedFrame fr)

theorem fstatStore {a : Addr} {k : Nat} (v : BitVec k) (fr : Frame copy32Keep m t)
    (lo : 0x123fe70 ≤ a.toNat) (hi : a.toNat + k/8 ≤ 0x123fef8) :
    Frame copy32Keep m (memStore t a v) :=
  Frame.afterWrite _ _ _ fr (by omega) fun _ hp l u => hp.2 ⟨by omega,by omega⟩

theorem FstatFill.track (h : FstatFill rs m n x) (w : InitialWorld) (i : Fin 16) :
    HighCert.ATrackX w (i ≠ 0) SysTransition.PhysKeep (fun _ => False)
      (UserCopy.Bulk.slotStores true i) (Direct.Fill.cost 32) x
      (Direct.Fill.Post 0x123fec0 0x202c62 0x123fed8 32 x) := by
  have c := h.fill
  have hd : Direct.Fill.Caller 0x123fec0 0x202c62 0x123fed8 32 x := by
    refine ⟨c.pc,c.sp,c.arg,c.len,fun _ => ?_,?_,c.disjoint,c.target,c.fetch⟩
    all_goals
      refine ⟨by decide,by decide,fun p l u => .inr (.inl ?_)⟩
      simp only [BitVec.reduceToNat] at l u
      omega
  have sp : x.regs[4] - 8#64 = 0x123fec0 := by rw [c.sp]; rfl
  have stackW : Inside SlotModel.Workspace (x.regs[4] - 8#64) 8 := by
    rw [sp]
    exact stack_ws _ (by decide) (by decide)
  apply SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.Fill.runTameP hd stackW c.area
  · intro j hj
    rw [sp]
    apply SysTransition.PhysKeep.not_high
    rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
    simp only [BitVec.reduceToNat]
    omega
  · exact copy32Free

structure FstatCleared (rs : Direct.ProcessRun.Regs) (m : Ram) (n : BitVec 16) (z : View) : Prop where
  pc : z.pc = 0x202c62
  sp : z.regs[4] = 0x123fed0
  bp : z.regs[5] = 0x123ff10
  bx : z.regs[3] = rs[2]
  proc : z.regs[15] = rs[7]
  file : z.regs[14] = ofilePointer n
  frame : Frame copy32Keep (fstatStack rs m) z.ram

theorem FstatFill.cleared (a : FstatFill rs m n x)
    (post : Direct.Fill.Post 0x123fec0 0x202c62 0x123fed8 32 x y)
    (mt : Matches y z) : FstatCleared rs m n z := by
  have keep : KeepsRegs [0,1,4] x.regs z.regs := by rw [mt.regs]; exact post.regs
  refine ⟨mt.pc.trans post.pc,by rw [mt.regs,post.sp]; rfl,
    (keep 5 (by decide) (by decide)).trans a.bp,(keep 3 (by decide) (by decide)).trans a.bx,
    (keep 15 (by decide) (by decide)).trans a.proc,(keep 14 (by decide) (by decide)).trans a.file,
    (a.frame.trans (post.frame.mono ?_)).trans (mt.mem.mono fun _ hp => hp.1)⟩
  rintro p ⟨_,out⟩
  unfold Direct.Fill.outside Direct.Fill.away Window
  unfold Window at out
  simp only [BitVec.reduceToNat]
  omega

theorem FstatCleared.object (a : FstatCleared rs m (Fcntl.file m i fd) z)
    (tables : RuntimeTables w m) (small : fd.toNat < 32) (valid : Fcntl.Valid (Fcntl.file m i fd)) :
    (memLoad z.ram (ofilePointer (Fcntl.file m i fd) + 8) 32).toNat < 256 := by
  rw [(scratchRecords (fstatFrame a.frame)).load (n := 32) (ofile8Area valid)]
  exact fstatObject tables small valid

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
