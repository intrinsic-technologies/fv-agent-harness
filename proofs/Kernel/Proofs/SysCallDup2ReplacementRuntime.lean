import Kernel.Proofs.SysCallDup2Runtime

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport (fdAddr)
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open Kernel.Proofs.Direct.FsRun (RuntimeTables Balanced Ends Metadata BootState WorkDir poolWords)
open Kernel.Proofs.KernelObjects.Ramfs (poolBase)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ObjectArea PutEffect Room)
open Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl (Valid counted file refAddr ref_nat slot_nat Caller
  Stack)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : Kernel.Spec.World.InitialWorld} {m r : Ram} {x y : View} {p : Fin 16} {ret : Addr}

theorem callAway (b : Body x y) (c : Caller x p ret) (deep : 0x1220060 ≤ x.regs[4].toNat)
    (ok : Valid (file x.ram p x.regs[6])) (small2 : x.regs[2].toNat < 32) :
    Frame Away x.ram (callRam x y p) := by
  obtain ⟨area,low⟩ := stackArea c.stack
  have okn : Valid (file y.ram p y.regs[6]) := by rw [file_body b]; exact ok
  have rn := ref_nat okn
  have hn := okn.2
  have addr := slot_nat p small2
  have hp := p.isLt
  have stk := c.stack
  unfold Stack at stk
  have sdown : (x.regs[4]-40).toNat = x.regs[4].toNat - 40 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 40 ≤ x.regs[4].toNat; omega))]
    rfl
  have down : ((x.regs[4]-40)-8).toNat = x.regs[4].toNat - 48 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 8 ≤ (x.regs[4]-40).toNat; omega)),
      sdown]
    change x.regs[4].toNat - 40 - 8 = _
    omega
  have f1 : Frame Away y.ram (frame (x.regs[4]-40) y) :=
    (frame_frame area y).mono fun q hq w => by unfold Window at w; unfold Away at hq; omega
  have f2 : Frame Away (frame (x.regs[4]-40) y)
      (counted (frame (x.regs[4]-40) y) (file y.ram p y.regs[6])) := by
    unfold counted
    refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
    intro q hq lo hi
    unfold Away at hq
    omega
  have f3 : Frame Away (counted (frame (x.regs[4]-40) y) (file y.ram p y.regs[6]))
      (Fcntl.put (counted (frame (x.regs[4]-40) y) (file y.ram p y.regs[6])) p x.regs[2] 0 0) :=
    (put_outside small2 _ _ _).mono fun q hq w => by unfold Window at w; unfold Away at hq; omega
  have f4 : Frame Away
      (Fcntl.put (counted (frame (x.regs[4]-40) y) (file y.ram p y.regs[6])) p x.regs[2] 0 0)
      (callRam x y p) := by
    unfold callRam
    refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
    intro q hq lo hi
    rw [down] at lo
    unfold Away at hq
    omega
  rw [← b.ram]
  exact f1.trans (f2.trans (f3.trans f4))

theorem release_runtime (b : Body x y) (c : Caller x p ret) (rt : RuntimeTables w x.ram)
    (deep : 0x1220060 ≤ x.regs[4].toNat)
    (small6 : x.regs[6].toNat < 32) (small2 : x.regs[2].toNat < 32)
    (ok : Valid (file x.ram p x.regs[6])) (occ : file x.ram p x.regs[2] ≠ 0)
    {bp bx : Addr} {mid : Ram}
    (put : PutEffect (callRam x y p) ((x.regs[4]-40)-8) bp bx
      (targetIndex x p occ (file_bound rt.files p small2)) poolWords mid)
    (a : BitVec 16) (f : BitVec 8) (srcA : a = file x.ram p x.regs[6]) :
    RuntimeTables w (Fcntl.put mid p x.regs[2] a f) := by
  obtain ⟨area,low⟩ := stackArea c.stack
  have okn : Valid (file y.ram p y.regs[6]) := by rw [file_body b]; exact ok
  have stk := c.stack
  unfold Stack at stk
  have sdown : (x.regs[4]-40).toNat = x.regs[4].toNat - 40 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 40 ≤ x.regs[4].toNat; omega))]
    rfl
  have st : Room (x.regs[4]-40) 48 := by unfold Room; omega
  have st' : Room ((x.regs[4]-40)-8) 40 := Room.next st
  have away := callAway b c deep ok small2
  have live := source_live b c rt.balanced small6 ok
  have filesC : FdTables (callRam x y p) := by
    unfold callRam
    rw [put_clear _ p small2]
    refine (push_tables (by omega) (by omega) _ _).1 ?_
    refine (FsRecovery.Close.clear_tables _ p ⟨x.regs[2].toNat,small2⟩).1 ?_
    refine (counted_tables okn live).1 ?_
    refine (frame_tables area low y).1 ?_
    rw [b.ram]; exact rt.files
  have bootC : BootState w (callRam x y p) := rt.boot.tables (away.mono fun q hq => by
    rcases hq with w | ⟨lo,hi⟩
    · unfold Window at w; exact .inl (by omega)
    · exact .inr ⟨by omega,by omega⟩) filesC
  have dirC : WorkDir (callRam x y p) := rt.dir.frame (away.mono fun q hq => by
    unfold Window at hq; exact .inr ⟨by omega,by omega⟩)
  have endsC : Ends (callRam x y p) := by
    refine rt.ends.keep (fun j => ?_) (fun i => by rw [pipes_away away i]; exact ⟨rfl,rfl,rfl⟩)
    have hj := j.isLt
    have push : openFile (callRam x y p) j =
        openFile (counted (frame (x.regs[4]-40) y) (file y.ram p y.regs[6])) j := by
      have pw : Frame ObjectArea
          (Fcntl.put (counted (frame (x.regs[4]-40) y) (file y.ram p y.regs[6])) p x.regs[2] 0 0)
          (callRam x y p) := by
        have down : ((x.regs[4]-40)-8).toNat = x.regs[4].toNat - 48 := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 8 ≤ (x.regs[4]-40).toNat; omega)),
            sdown]
          change x.regs[4].toNat - 40 - 8 = _
          omega
        unfold callRam
        refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
        intro q hq lo _
        rw [down] at lo
        unfold ObjectArea at hq
        omega
      rw [FsRecovery.Close.same_file pw j,FsRecovery.Close.same_file (put_objects small2 _ _ _) j]
    have fobj : openFile (frame (x.regs[4]-40) y) j = openFile x.ram j := by
      rw [← b.ram]
      exact FsRecovery.Close.same_file ((frame_frame area y).mono fun q hq w => by
        unfold ObjectArea at hq; unfold Window at w; have := area.1; omega) j
    obtain ⟨kind,obj⟩ := counted_fields okn (frame (x.regs[4]-40) y) j
    have rc := refs_counted_eq okn j (by rw [fobj]; exact refs_bound rt.balanced j)
    rw [push]
    refine ⟨?_,by rw [kind,fobj],by rw [obj,fobj]⟩
    rw [rc,fobj]
    by_cases e : j.val = (file y.ram p y.regs[6]).toNat - 1
    · have : j = ⟨(file y.ram p y.regs[6]).toNat - 1,by have := okn.2; omega⟩ := Fin.ext e
      have l := live
      rw [← this,fobj] at l
      rw [ite_eq_left e]
      omega
    · rw [ite_eq_right e]
      omega
  have filesM : FdTables mid := (put.tables st').1 filesC
  have baseM : poolBase mid = poolBase (callRam x y p) := by
    unfold poolBase
    apply (put.low st').load
    refine ⟨by decide,by decide,fun q _ hi => ?_⟩
    change q.toNat < 0x20d000 + 8 at hi
    omega
  have bootM : BootState w mid :=
    ⟨put.inv st' bootC.fs,put.secret st' bootC.key,bootC.work.frame (put.index st'),
      baseM.trans bootC.pool⟩
  have dirM : WorkDir mid := dirC.frame (put.work st' (by rw [dirC.nlink]; decide))
  have endsM : Ends mid := put.ends st' endsC
  have instAway : Frame Away mid (Fcntl.put mid p x.regs[2] a f) := by
    have addr := slot_nat p small2
    have hp := p.isLt
    exact (put_outside small2 _ _ _).mono fun q hq w => by
      unfold Window at w; unfold Away at hq; omega
  have filesF : FdTables (Fcntl.put mid p x.regs[2] a f) := by
    refine (install_tables _ p small2 a ?_ f).1 filesM
    rw [srcA]
    exact ok.2
  refine ⟨bootM.tables (instAway.mono fun q hq => ?_) filesF,
    dirM.frame (instAway.mono fun q hq => ?_),filesF,
    release_balanced b c rt.balanced deep small2 ok occ rt.files put a f srcA,
    endsM.keep (fun j => ?_) (fun i => by rw [pipes_away instAway i]; exact ⟨rfl,rfl,rfl⟩)⟩
  · rcases hq with w | ⟨lo,hi⟩
    · unfold Window at w; exact .inl (by omega)
    · exact .inr ⟨by omega,by omega⟩
  · unfold Window at hq; exact .inr ⟨by omega,by omega⟩
  · rw [FsRecovery.Close.same_file (put_objects small2 _ _ _) j]
    exact ⟨Iff.rfl,rfl,rfl⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
