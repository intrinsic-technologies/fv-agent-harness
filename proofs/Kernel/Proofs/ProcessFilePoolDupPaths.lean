import Kernel.Proofs.ProcessFilePoolDupFrame

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Pool
open Kernel.Proofs.Direct.ProcessFilePool (Tracked)
open Kernel.Proofs.Registry.PC.Avoid (OtherSite)
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport (fdAddr)
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open Kernel.Proofs.KernelObjects.Ramfs (RamfsInv)
open Kernel.Proofs.Direct.FsRun (Balanced)
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseAll ReleaseP Room putCost putMemory
  PutEffect PutFixed UsedAt)
open Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl (Valid counted file flags Stack Caller)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {x y : View} {p : Fin 16} {ret : Addr} {words : Nat}

theorem uponEmpty (peer : p ≠ 1) (bal : Balanced x.ram) (b : Body x y) (c : Caller x p ret) (small6 : x.regs[6].toNat < 32)
    (small2 : x.regs[2].toNat < 32) (ok : Valid (file x.ram p x.regs[6]))
    (empty : file x.ram p x.regs[2] = 0) :
    Tracked FsRecovery.Close.Reap.ReleaseAll OtherSite 26 y (fun z => z.pc = ret ∧
      z.regs[4] = x.regs[4]+8 ∧ z.regs[0] = x.regs[2] ∧ KeepsRegs [0,1,4] x.regs z.regs ∧
      z.ram = emptyRam x y p) := by
  obtain ⟨area,low⟩ := stackArea c.stack
  have area48 := stackArea48 c.stack
  have y4 : y.regs[4] = x.regs[4] := b.regs 4 (by decide) (by decide)
  have y7 : y.regs[7] = procAddr p := (b.regs 7 (by decide) (by decide)).trans c.arg
  have y6 : y.regs[6] = x.regs[6] := b.regs 6 (by decide) (by decide)
  have y2 : y.regs[2] = x.regs[2] := b.regs 2 (by decide) (by decide)
  have sp_y : y.regs[4] = (x.regs[4]-40)+40 := y4.trans (BitVec.sub_add_cancel _ _).symm
  have small6' : y.regs[6].toNat < 32 := by rw [y6]; exact small6
  have small2' : y.regs[2].toNat < 32 := by rw [y2]; exact small2
  have okn : Valid (file y.ram p y.regs[6]) := by rw [b.ram,y6]; exact ok
  have word : memLoad y.ram ((x.regs[4]-40)+40) 64 = ret := by
    rw [BitVec.sub_add_cancel,b.ram]; exact c.word
  have w0 : Words (x.regs[4]-40) ret y (frame (x.regs[4]-40) y) := frame_words area48 word
  refine Tracked.bind (k := 20) (Tracked.journal (U := fun _ => True)
    (Kernel.Proofs.PoolDup.Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Reap.pushes b.pc sp_y area low)) ?_
  intro z1 h1
  refine Tracked.bind (k := 17) (Tracked.journal (U := fun _ => True)
    (Kernel.Proofs.PoolDup.Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Reap.loads h1 y7 small6' area low)) ?_
  intro z2 h2
  have d2 : z2.regs[7] = procAddr p := (h2.keep 7 (by decide) (by decide)).trans y7
  have r2 : z2.regs[2] = y.regs[2] := h2.keep 2 (by decide) (by decide)
  have s2 : z2.regs[2].toNat < 32 := by rw [r2]; exact small2'
  let src : Fin 128 := ⟨(file y.ram p y.regs[6]).toNat-1,by have := okn.2; omega⟩
  have srcLive : (openFile (frame (x.regs[4]-40) y) src).refs ≠ 0 := by
    have hs := src.isLt
    have fw : Frame (Window (0x211d60 + 24*src.val) 4) y.ram (frame (x.regs[4]-40) y) :=
      (frame_frame area y).mono fun q hq => by unfold Window at hq ⊢; omega
    rw [refs_frame src fw,b.ram]
    apply live_of_slot bal p ⟨y.regs[6].toNat,small6'⟩ src
    rw [slot_u16 x.ram p small6']
    show _ = ((file y.ram p y.regs[6]).toNat - 1) + 1
    have v := okn.1
    rw [b.ram] at v ⊢
    omega
  refine Tracked.bind (k := 13) (Pool.acquireAvoid h2.pc h2.bx okn (by rw [h2.ram]; exact srcLive) d2 s2) ?_
  rintro z3 ⟨pc3,keep3,ram3,slot3⟩
  have d3 : z3.regs[7] = procAddr p := (keep3 7 (by decide) (by decide)).trans d2
  have r3 : z3.regs[2] = y.regs[2] := (keep3 2 (by decide) (by decide)).trans r2
  have s3 : z3.regs[2].toNat < 32 := by rw [r3]; exact small2'
  have empty3 : file z3.ram p z3.regs[2] = 0 := by
    have e : file z3.ram p z3.regs[2] = file z2.ram p z2.regs[2] := by
      show memLoad z3.ram (slotAddr (procAddr p) z3.regs[2]) 16 = file z2.ram p z2.regs[2]
      rw [← d3]
      exact slot3
    rw [e,h2.ram,r2,frame_file area low y p small2',b.ram,y2]
    exact empty
  refine Tracked.bind (k := 10) (Tracked.journal (U := fun _ => True)
    (Kernel.Proofs.PoolDup.Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Reap.target pc3 d3 s3)) ?_
  rintro z4 ⟨pc4,ax4,keep4,ram4⟩
  rw [ite_eq_left empty3] at pc4
  have d4 : z4.regs[7] = procAddr p := (keep4 7 (by decide) (by decide)).trans d3
  have r4 : z4.regs[2] = y.regs[2] := (keep4 2 (by decide) (by decide)).trans r3
  have s4 : z4.regs[2].toNat < 32 := by rw [r4]; exact small2'
  refine Tracked.bind (k := 6) (Pool.install peer pc4 d4 s4) ?_
  rintro z5 ⟨pc5,ax5,keep5,ram5⟩
  have bx4 : z4.regs[3] = (file y.ram p y.regs[6]).setWidth 64 :=
    (keep4 3 (by decide) (by decide)).trans ((keep3 3 (by decide) (by decide)).trans h2.bx)
  have r14 : z4.regs[14] = (flags y.ram p y.regs[6]).setWidth 64 :=
    (keep4 14 (by decide) (by decide)).trans ((keep3 14 (by decide) (by decide)).trans h2.r14)
  have mem5 : z5.ram = emptyRam x y p := by
    rw [ram5,ram4,ram3,h2.ram,r4,bx4,r14,y2]
    rfl
  have w5 : Words (x.regs[4]-40) ret y z5.ram := by
    refine w0.frame area48 ?_
    rw [ram5,ram4,ram3,h2.ram]
    exact stores_keep low okn s4 _ _ _
  have sp5 : z5.regs[4] = x.regs[4]-40 :=
    (keep5 4 (by decide) (by decide)).trans ((keep4 4 (by decide) (by decide)).trans
      ((keep3 4 (by decide) (by decide)).trans h2.sp))
  refine (Tracked.journal (U := fun _ => True)
    (Kernel.Proofs.PoolDup.Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Reap.restore pc5 sp5 area48 c.low w5)).weaken ?_
  intro z hz
  refine ⟨hz.pc,?_,?_,?_,hz.ram.trans mem5⟩
  · rw [hz.sp]
    bv_omega
  · exact (hz.keep 0 (by decide) (by decide)).trans (ax5.trans (r4.trans y2))
  · intro j hj ne
    simp at ne
    by_cases h3 : j = 3
    · subst h3; exact hz.bx.trans (b.regs 3 (by decide) (by decide))
    by_cases h5 : j = 5
    · subst h5; exact hz.bp.trans (b.regs 5 (by decide) (by decide))
    by_cases h12 : j = 12
    · subst h12; exact hz.r12.trans (b.regs 12 (by decide) (by decide))
    by_cases h14 : j = 14
    · subst h14; exact hz.r14.trans (b.regs 14 (by decide) (by decide))
    by_cases h15 : j = 15
    · subst h15; exact hz.r15.trans (b.regs 15 (by decide) (by decide))
    exact (hz.keep j hj (by simp; omega)).trans ((keep5 j hj (by simp; omega)).trans
      ((keep4 j hj (by simp; omega)).trans ((keep3 j hj (by simp; omega)).trans
      ((h2.keep j hj (by simp; omega)).trans (b.regs j hj (by simp; omega))))))

theorem uponRelease (peer : p ≠ 1) (b : Body x y) (c : Caller x p ret) (deep : 0x1220060 ≤ x.regs[4].toNat)
    (small6 : x.regs[6].toNat < 32) (small2 : x.regs[2].toNat < 32)
    (ok : Valid (file x.ram p x.regs[6])) (occ : file x.ram p x.regs[2] ≠ 0)
    (tables : FdTables x.ram) (bal : Balanced x.ram) (inv : RamfsInv words x.ram)
    (hw : words ≤ 0x40000) {U : Fin 4 → Prop}
    (keep : ∀ q, U q → UsedAt (putMemory (callRam x y p) ((x.regs[4]-40)-8) ((x.regs[4]-40)+32)
      ((file y.ram p y.regs[6]).setWidth 64) (targetIndex x p occ (file_bound tables p small2))) q) :
    let j := targetIndex x p occ (file_bound tables p small2)
    Tracked (FsRecovery.Close.Reap.ReleaseP U) OtherSite (releaseCost x y p j) y (fun z => z.pc = ret ∧
      z.regs[4] = x.regs[4]+8 ∧ z.regs[0] = x.regs[2] ∧ KeepsRegs [0,1,4,6] x.regs z.regs ∧
      ∃ mid, PutEffect (callRam x y p) ((x.regs[4]-40)-8) ((x.regs[4]-40)+32)
        ((file y.ram p y.regs[6]).setWidth 64) j words mid ∧
        z.ram = Fcntl.put mid p x.regs[2] (((file y.ram p y.regs[6]).setWidth 64).setWidth 16)
          (((flags y.ram p y.regs[6]).setWidth 64).setWidth 8 &&& 2)) := by
  intro j
  obtain ⟨area,low⟩ := stackArea c.stack
  have area48 := stackArea48 c.stack
  have stk := c.stack
  unfold Stack at stk
  have sdown : (x.regs[4]-40).toNat = x.regs[4].toNat - 40 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 40 ≤ x.regs[4].toNat; omega))]
    rfl
  have st : Room (x.regs[4]-40) 48 := by unfold Room; omega
  have st' : Room ((x.regs[4]-40)-8) 40 := Room.next st
  have y4 : y.regs[4] = x.regs[4] := b.regs 4 (by decide) (by decide)
  have y7 : y.regs[7] = procAddr p := (b.regs 7 (by decide) (by decide)).trans c.arg
  have y6 : y.regs[6] = x.regs[6] := b.regs 6 (by decide) (by decide)
  have y2 : y.regs[2] = x.regs[2] := b.regs 2 (by decide) (by decide)
  have sp_y : y.regs[4] = (x.regs[4]-40)+40 := y4.trans (BitVec.sub_add_cancel _ _).symm
  have small6' : y.regs[6].toNat < 32 := by rw [y6]; exact small6
  have small2' : y.regs[2].toNat < 32 := by rw [y2]; exact small2
  have okn : Valid (file y.ram p y.regs[6]) := by rw [b.ram,y6]; exact ok
  have word : memLoad y.ram ((x.regs[4]-40)+40) 64 = ret := by
    rw [BitVec.sub_add_cancel,b.ram]; exact c.word
  have w0 : Words (x.regs[4]-40) ret y (frame (x.regs[4]-40) y) := frame_words area48 word
  have fileT : file y.ram p y.regs[2] = file x.ram p x.regs[2] := by rw [b.ram,y2]
  have jslot : (file x.ram p x.regs[2]).toNat = j.val + 1 := by
    have nz : (file x.ram p x.regs[2]).toNat ≠ 0 := fun h => occ (BitVec.eq_of_toNat_eq h)
    show _ = ((file x.ram p x.regs[2]).toNat - 1) + 1
    omega
  unfold releaseCost
  refine Tracked.bind (Tracked.journal (U := U)
    (Kernel.Proofs.PoolDup.Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Reap.pushesWithFramePointer b.pc sp_y area low)) ?_
  intro z1 h1
  refine Tracked.bind (Tracked.journal (U := U)
    (Kernel.Proofs.PoolDup.Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Reap.loadsWithFramePointer h1.toPushed y7 small6' area low)) ?_
  rintro z2 ⟨h2,bp2⟩
  have d2 : z2.regs[7] = procAddr p := (h2.keep 7 (by decide) (by decide)).trans y7
  have r2 : z2.regs[2] = y.regs[2] := h2.keep 2 (by decide) (by decide)
  have s2 : z2.regs[2].toNat < 32 := by rw [r2]; exact small2'
  let src : Fin 128 := ⟨(file y.ram p y.regs[6]).toNat-1,by have := okn.2; omega⟩
  have srcLive : (openFile (frame (x.regs[4]-40) y) src).refs ≠ 0 := by
    have hs := src.isLt
    have fw : Frame (Window (0x211d60 + 24*src.val) 4) y.ram (frame (x.regs[4]-40) y) :=
      (frame_frame area y).mono fun q hq => by unfold Window at hq ⊢; omega
    rw [refs_frame src fw,b.ram]
    apply live_of_slot bal p ⟨y.regs[6].toNat,small6'⟩ src
    rw [slot_u16 x.ram p small6']
    show _ = ((file y.ram p y.regs[6]).toNat - 1) + 1
    have v := okn.1
    rw [b.ram] at v ⊢
    omega
  refine Tracked.bind ((Pool.acquireAvoid h2.pc h2.bx okn (by rw [h2.ram]; exact srcLive) d2 s2).mono fun _ hp => FsRecovery.Close.Reap.ReleaseAll.of hp) ?_
  rintro z3 ⟨pc3,keep3,ram3,slot3⟩
  have d3 : z3.regs[7] = procAddr p := (keep3 7 (by decide) (by decide)).trans d2
  have r3 : z3.regs[2] = y.regs[2] := (keep3 2 (by decide) (by decide)).trans r2
  have s3 : z3.regs[2].toNat < 32 := by rw [r3]; exact small2'
  have file3 : file z3.ram p z3.regs[2] = file x.ram p x.regs[2] := by
    have e : file z3.ram p z3.regs[2] = file z2.ram p z2.regs[2] := by
      show memLoad z3.ram (slotAddr (procAddr p) z3.regs[2]) 16 = file z2.ram p z2.regs[2]
      rw [← d3]
      exact slot3
    rw [e,h2.ram,r2,frame_file area low y p small2',fileT]
  refine Tracked.bind (Tracked.journal (U := U)
    (Kernel.Proofs.PoolDup.Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Reap.target pc3 d3 s3)) ?_
  rintro z4 ⟨pc4,ax4,keep4,ram4⟩
  rw [file3,ite_eq_right occ] at pc4
  have d4 : z4.regs[7] = procAddr p := (keep4 7 (by decide) (by decide)).trans d3
  have r4 : z4.regs[2] = y.regs[2] := (keep4 2 (by decide) (by decide)).trans r3
  have s4 : z4.regs[2].toNat < 32 := by rw [r4]; exact small2'
  have sp4 : z4.regs[4] = x.regs[4]-40 :=
    (keep4 4 (by decide) (by decide)).trans ((keep3 4 (by decide) (by decide)).trans h2.sp)
  have ax4' : z4.regs[0] = (file x.ram p x.regs[2]).setWidth 64 := by rw [ax4,file3]
  refine Tracked.bind ((Pool.releaseCall peer pc4 d4 s4 sp4 st ax4' jslot).mono
    fun _ hp => FsRecovery.Close.Reap.ReleaseAll.of hp) ?_
  intro z5 c5
  have ram4' : z4.ram = counted (frame (x.regs[4]-40) y) (file y.ram p y.regs[6]) := by
    rw [ram4,ram3,h2.ram]
  have ram5 : z5.ram = callRam x y p := by rw [c5.ram,ram4',r4,y2]; rfl
  have bp5 : z5.regs[5] = (x.regs[4]-40)+32 :=
    (c5.keep 5 (by decide) (by decide)).trans ((keep4 5 (by decide) (by decide)).trans
      ((keep3 5 (by decide) (by decide)).trans (bp2.trans h1.bp)))
  have bx5 : z5.regs[3] = (file y.ram p y.regs[6]).setWidth 64 :=
    (c5.keep 3 (by decide) (by decide)).trans ((keep4 3 (by decide) (by decide)).trans
      ((keep3 3 (by decide) (by decide)).trans h2.bx))
  have hj := j.isLt
  have entryWin (q : Addr) (hq : Window (0x211d60 + 24*j.val) 4 q) :
      ¬ Window (x.regs[4]-40).toNat 40 q := by unfold Window at hq ⊢; omega
  have frameEntry : Frame (Window (0x211d60 + 24*j.val) 4) y.ram (frame (x.regs[4]-40) y) :=
    (frame_frame area y).mono entryWin
  have pushFrame (m : Ram) (P : Addr → Prop)
      (away : ∀ q, P q → q.toNat < (x.regs[4].toNat - 48) ∨ x.regs[4].toNat - 40 ≤ q.toNat) :
      Frame P m (memStore m ((x.regs[4]-40)-8) (0x202e90 : Addr)) := by
    have down : ((x.regs[4]-40)-8).toNat = x.regs[4].toNat - 48 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 8 ≤ (x.regs[4]-40).toNat; omega)),
        sdown]
      change x.regs[4].toNat - 40 - 8 = _
      omega
    refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
    intro q hq lo hi
    rw [down] at lo hi
    rcases away q hq with h | h <;> omega
  have putEntry (m : Ram) (a : BitVec 16) (b8 : BitVec 8) :
      Frame (Window (0x211d60 + 24*j.val) 4) m (Fcntl.put m p y.regs[2] a b8) := by
    have addr := Fcntl.slot_nat p small2'
    have flag := Fcntl.flag_nat p small2'
    have hp := p.isLt
    unfold Fcntl.put
    refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (.refl _) (by omega) ?_) (by omega) ?_
    all_goals intro q hq lo up; unfold Window at hq; omega
  have liveX : (openFile x.ram j).refs ≠ 0 :=
    live_of_slot bal p ⟨x.regs[2].toNat,small2⟩ j (by rw [slot_u16 x.ram p small2]; exact jslot)
  have liveF : (openFile (frame (x.regs[4]-40) y) j).refs ≠ 0 := by
    rw [refs_frame j frameEntry,b.ram]; exact liveX
  have bndF : (openFile (frame (x.regs[4]-40) y) j).refs ≤ 512 := by
    rw [refs_frame j frameEntry,b.ram]; exact refs_bound bal j
  have liveC := refs_counted' okn j bndF liveF
  have live5 : (openFile z5.ram j).refs ≠ 0 := by
    rw [ram5,callRam,← y2,refs_frame j (pushFrame _ _ (fun q hq => by unfold Window at hq; omega)),
      refs_frame j (putEntry _ _ _)]
    exact liveC
  have tables5 : FdTables z5.ram := by
    rw [ram5,callRam,put_clear _ p small2]
    refine (push_tables (by omega) (by omega) _ _).1 ?_
    refine (FsRecovery.Close.clear_tables _ p ⟨x.regs[2].toNat,small2⟩).1 ?_
    refine (counted_tables okn srcLive).1 ?_
    refine (frame_tables area low y).1 ?_
    rw [b.ram]; exact tables
  have inv5 : RamfsInv words z5.ram := by
    rw [ram5,callRam,put_clear _ p small2]
    refine push_inv (by omega) (by omega) ?_ _
    refine FsRecovery.Close.clear_inv ?_ p ⟨x.regs[2].toNat,small2⟩
    refine counted_inv ?_ okn
    refine frame_inv area low ?_
    rw [b.ram]; exact inv
  have keep5 : ∀ q, U q → UsedAt (putMemory z5.ram ((x.regs[4]-40)-8) z5.regs[5] z5.regs[3] j) q := by
    rw [ram5,bp5,bx5]; exact keep
  have cert := Pool.invoke (U := U) c5 live5 tables5 hw inv5 st' keep5
  have cost : putCost z5.ram ((x.regs[4]-40)-8) z5.regs[5] z5.regs[3] j =
      putCost (callRam x y p) ((x.regs[4]-40)-8) ((x.regs[4]-40)+32)
        ((file y.ram p y.regs[6]).setWidth 64) j := by rw [ram5,bp5,bx5]
  rw [cost] at cert
  refine Tracked.bind cert ?_
  intro u hu
  have du : u.regs[7] = procAddr p := hu.di.trans d4
  have su : u.regs[2].toNat < 32 := by rw [hu.dx]; exact s4
  refine Tracked.bind ((Pool.install peer hu.pc du su).mono fun _ hp => FsRecovery.Close.Reap.ReleaseAll.of hp) ?_
  rintro z6 ⟨pc6,ax6,keep6,ram6⟩
  have bxu : u.regs[3] = (file y.ram p y.regs[6]).setWidth 64 :=
    (hu.keep 3 (by decide) (by decide)).trans bx5
  have r14u : u.regs[14] = (flags y.ram p y.regs[6]).setWidth 64 :=
    (hu.keep 14 (by decide) (by decide)).trans ((c5.keep 14 (by decide) (by decide)).trans
      ((keep4 14 (by decide) (by decide)).trans ((keep3 14 (by decide) (by decide)).trans h2.r14)))
  have w6 : Words (x.regs[4]-40) ret y z6.ram := by
    have a1 : Frame (Window (x.regs[4]-40).toNat 48) (frame (x.regs[4]-40) y)
        (Fcntl.put (counted (frame (x.regs[4]-40) y) (file y.ram p y.regs[6])) p y.regs[2] 0 0) :=
      stores_keep low okn small2' _ _ _
    have a2 : Frame (Window (x.regs[4]-40).toNat 48)
        (Fcntl.put (counted (frame (x.regs[4]-40) y) (file y.ram p y.regs[6])) p y.regs[2] 0 0)
        (callRam x y p) := by
      rw [callRam,← y2]
      exact pushFrame _ _ (fun q hq => by unfold Window at hq; omega)
    have a3 : Frame (Window (x.regs[4]-40).toNat 48) z5.ram u.ram :=
      (hu.effect.frame st').mono fun q hq => by
        have down : ((x.regs[4]-40)-8).toNat = x.regs[4].toNat - 48 := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 8 ≤ (x.regs[4]-40).toNat; omega)),
            sdown]
          change x.regs[4].toNat - 40 - 8 = _
          omega
        unfold Window at hq
        refine ⟨.inr (by rw [down]; omega),.inr (by omega),.inr (by omega),fun _ => .inr (by omega)⟩
    have a4 : Frame (Window (x.regs[4]-40).toNat 48) u.ram z6.ram := by
      rw [ram6]; exact put_keep low su _ _ _
    refine w0.frame area48 (a1.trans (a2.trans ?_))
    rw [← ram5]
    exact a3.trans a4
  have sp6 : z6.regs[4] = x.regs[4]-40 := (keep6 4 (by decide) (by decide)).trans hu.sp
  refine (Tracked.journal (U := U)
    (Kernel.Proofs.PoolDup.Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Reap.restore pc6 sp6 area48 c.low w6)).weaken ?_
  intro z hz
  refine ⟨hz.pc,?_,?_,?_,⟨u.ram,?_,?_⟩⟩
  · rw [hz.sp]
    bv_omega
  · exact (hz.keep 0 (by decide) (by decide)).trans (ax6.trans (hu.dx.trans (r4.trans y2)))
  · intro j' hj ne
    simp at ne
    by_cases h3 : j' = 3
    · subst h3; exact hz.bx.trans (b.regs 3 (by decide) (by decide))
    by_cases h5 : j' = 5
    · subst h5; exact hz.bp.trans (b.regs 5 (by decide) (by decide))
    by_cases h12 : j' = 12
    · subst h12; exact hz.r12.trans (b.regs 12 (by decide) (by decide))
    by_cases h14 : j' = 14
    · subst h14; exact hz.r14.trans (b.regs 14 (by decide) (by decide))
    by_cases h15 : j' = 15
    · subst h15; exact hz.r15.trans (b.regs 15 (by decide) (by decide))
    by_cases h2' : j' = 2
    · subst h2'
      exact (hz.keep 2 (by decide) (by decide)).trans ((keep6 2 (by decide) (by decide)).trans
        (hu.dx.trans (r4.trans y2)))
    by_cases h7 : j' = 7
    · subst h7
      exact (hz.keep 7 (by decide) (by decide)).trans ((keep6 7 (by decide) (by decide)).trans
        (du.trans c.arg.symm))
    exact (hz.keep j' hj (by simp; omega)).trans ((keep6 j' hj (by simp; omega)).trans
      ((hu.keep j' hj (by simp; omega)).trans ((c5.keep j' hj (by simp; omega)).trans
      ((keep4 j' hj (by simp; omega)).trans ((keep3 j' hj (by simp; omega)).trans
      ((h2.keep j' hj (by simp; omega)).trans (b.regs j' hj (by simp; omega))))))))
  · have e := hu.effect
    rw [bp5,bx5] at e
    rw [← ram5]; exact e
  · rw [hz.ram,ram6,hu.dx,r4,y2,bxu,r14u]

theorem run (peer : p ≠ 1) (pc : x.pc = 0x202df0) (c : Caller x p ret) (deep : 0x1220060 ≤ x.regs[4].toNat)
    (tables : FdTables x.ram) (bal : Balanced x.ram) (inv : RamfsInv words x.ram)
    (hw : words ≤ 0x40000) :
    Tracked (FsRecovery.Close.Reap.ReleaseP (UseSet x p tables)) OtherSite
      (prologueCost x p + tailCost x p tables) x (Dup2Post x p ret words tables) := by
  have pro := Tracked.journal (U := UseSet x p tables)
    (Reap.Prologue.Checked.SlotModel.FsRun.Dup2.prologue pc c)
  refine Tracked.bind pro ?_
  intro y hy
  unfold tailCost
  by_cases e : Early x p
  · rw [dite_eq_left e]
    rw [ite_eq_left e] at hy
    exact .done (.inl ⟨e,hy⟩)
  rw [dite_eq_right e]
  rw [ite_eq_right e] at hy
  obtain ⟨small6,small2,ok⟩ := notEarly e
  by_cases h : file x.ram p x.regs[2] = 0
  · rw [dite_eq_left h]
    exact ((uponEmpty peer bal hy c small6 small2 ok h).mono fun _ hp => FsRecovery.Close.Reap.ReleaseAll.of hp).weaken
      fun z hz => .inr (.inl ⟨y,hy,e,h,hz⟩)
  · rw [dite_eq_right h,← releaseCost_body hy]
    have k : ∀ q, UseSet x p tables q → UsedAt (putMemory (callRam x y p) ((x.regs[4]-40)-8)
        ((x.regs[4]-40)+32) ((file y.ram p y.regs[6]).setWidth 64)
        (targetIndex x p h (file_bound tables p small2))) q := by
      have e1 : callRam x y p = callRam x x p := by unfold callRam; rw [frame_body hy,file_body hy]
      rw [e1,file_body hy]
      exact fun q hq => hq e h small2
    exact (uponRelease (words := words) peer hy c deep small6 small2 ok h tables bal inv hw k).weaken
      fun z hz => .inr (.inr ⟨y,h,small2,hy,e,hz⟩)

end Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Pool
