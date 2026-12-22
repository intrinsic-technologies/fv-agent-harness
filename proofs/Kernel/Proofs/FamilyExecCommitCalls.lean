import Kernel.Proofs.FamilyExecCommitPending
import Kernel.Proofs.FamilyExecCommitSites

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Direct.ProcessRun (entryAddr)
open Direct.LoaderBoundary (AvoidCert)
open Direct.FsRun (RuntimeTables Records poolWords pool_size)
open SlotModel.FsRecovery.Close (Room Exit ReleaseP UsedAt)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {i : Fin 16} {rs : Direct.ProcessRun.Regs} {m : Ram}
  {x y z t : View}

theorem execSweepRoom : Room 0x123fe98 72 := ⟨by decide,by decide⟩

theorem execCallFrame (m : Ram) (ret : Addr) :
    Frame Records m (memStore m 0x123fe98 ret) := by
  refine Frame.afterWrite _ _ _ (.refl _) (by decide) ?_
  intro p hp lo hi
  unfold Records at hp
  simp only [BitVec.reduceToNat] at lo
  omega

structure SweepAt (i : Fin 16) (x y : View) : Prop where
  pc : y.pc = 0x202310
  sp : y.regs[4] = 0x123fe98
  bp : y.regs[5] = 0x123ff10
  bx : y.regs[3] = entryAddr i
  arg : y.regs[7] = entryAddr i
  r14 : y.regs[14] = x.regs[14]
  ram : y.ram = memStore x.ram 0x123fe98 0x201c26#64

theorem callSweep (h : ExecPre.Ready i rs m x) :
    Kernel.Proofs.Registry.PC.Journal.Cert 2 x (SweepAt i x) := by
  apply AvoidCert.atPc h.pc
  slot_avoid_step (mark _ _ SlotModel.ProcessRun.ip201c1e rfl unchanged) with []
  refine AvoidCert.call (mark _ _ SlotModel.ProcessRun.ip201c21 rfl unchanged) 0x202310 0x201c26
    (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · rw [h.sp]
    exact ⟨by decide,by decide,fun _ lo hi => .inr (.inl
      ⟨Nat.le_trans (by decide) lo,Nat.lt_of_lt_of_le hi (by decide)⟩)⟩
  · rw [h.sp]
    exact Kernel.Proofs.Registry.PC.Journal.above (by decide) (by decide)
  apply AvoidCert.done
  exact ⟨rfl,by simp [h.sp],by simp [h.bp],by simp [h.proc],by simp [h.proc],by simp,
    by simp [h.sp]⟩

theorem SweepAt.tables (h : SweepAt i x y) (tables : RuntimeTables w x.ram) :
    RuntimeTables w y.ram := by
  rw [h.ram]
  exact tables.frame (execCallFrame _ _)

theorem SweepAt.survivors (h : SweepAt i x y) : ExecSurvivors i x.ram y.ram := by
  rw [h.ram]
  intro v _
  apply (execCallFrame _ _).mono
  intro p hp
  have win := hp.bounds
  unfold Window at win
  unfold Records
  omega

structure ImageAt (i : Fin 16) (z t : View) : Prop where
  pc : t.pc = 0x2016d0
  sp : t.regs[4] = 0x123fe98
  bp : t.regs[5] = 0x123ff10
  bx : t.regs[3] = entryAddr i
  arg : t.regs[7] = entryAddr i
  src : t.regs[6] = 0x123fec0
  info : t.regs[2] = 0x123fea8
  ram : t.ram = memStore z.ram 0x123fe98 0x201c36#64

theorem callImage (h : SweepAt i x y) (out : Exit y true 0x123fe98 0x201c26 i poolWords z) :
    Kernel.Proofs.Registry.PC.Journal.Cert 4 z (ImageAt i z) := by
  have bp := (out.keep 5 (by decide) (by decide)).trans h.bp
  have bx := (out.keep 3 (by decide) (by decide)).trans h.bx
  apply AvoidCert.atPc out.pc
  slot_avoid_step (mark _ _ SlotModel.ProcessRun.ip201c26 rfl unchanged) with [bp]
  slot_avoid_step (mark _ _ SlotModel.ProcessRun.ip201c2a rfl unchanged) with [bp]
  slot_avoid_step (mark _ _ SlotModel.ProcessRun.ip201c2e rfl unchanged) with []
  refine AvoidCert.call (mark _ _ SlotModel.ProcessRun.ip201c31 rfl unchanged) 0x2016d0 0x201c36
    (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · rw [out.sp]
    exact ⟨by decide,by decide,fun _ lo hi => .inr (.inl
      ⟨Nat.le_trans (by decide) lo,Nat.lt_of_lt_of_le hi (by decide)⟩)⟩
  · rw [out.sp]
    exact Kernel.Proofs.Registry.PC.Journal.above (by decide) (by decide)
  apply AvoidCert.done
  exact ⟨rfl,by simp [out.sp],by simp [bp],by simp [bx],by simp [bx],by simp,by simp,
    by simp [out.sp]⟩

theorem ImageAt.ret (h : ImageAt i z t) : memLoad t.ram 0x123fe98 64 = 0x201c36 := by
  rw [h.ram]
  exact word64_at _ _ _

theorem ImageAt.tables (h : ImageAt i z t) (call : SweepAt i x y)
    (out : Exit y true 0x123fe98 0x201c26 i poolWords z) (tables : RuntimeTables w x.ram) :
    RuntimeTables w t.ram := by
  rw [h.ram]
  exact (out.effect.runtime execSweepRoom (call.tables tables)).frame (execCallFrame _ _)

theorem ImageAt.survivors (h : ImageAt i z t) (call : SweepAt i x y)
    (out : Exit y true 0x123fe98 0x201c26 i poolWords z) : ExecSurvivors i x.ram t.ram := by
  rw [h.ram]
  refine (call.survivors.trans (.close out.effect execSweepRoom)).trans ?_
  intro v _
  apply (execCallFrame _ _).mono
  intro p hp
  have win := hp.bounds
  unfold Window at win
  unfold Records
  omega

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
