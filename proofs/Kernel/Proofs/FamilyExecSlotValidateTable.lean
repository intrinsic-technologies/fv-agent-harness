import Kernel.Proofs.FamilyExecSlotValidateHead
import Kernel.Proofs.RoleLoaderValidateTable

namespace Kernel.Proofs.Direct.ProcRecovery.Validate
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.ElfLoader Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.ProcRecovery.Load (refView)
open Kernel.Proofs.Direct.SlotModel.HighCert (ATrackS)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {i : Fin 16} {K D : Addr → Prop} {x y z f : View} {n : Nat}

theorem tableStageS {k : Nat} {R : View → Prop} (hw : valid w)
    (kf : ∀ p, K p → ¬ SlotModel.StackCopy.KStack p)
    (kelf : ∀ p, K p → ¬ (0x629580 ≤ p.toNat ∧ p.toNat < 0x629940))
    (h : Caller 0x123fe00 0x201c12 0x123fec0 0x123fea8 x)
    (rs : ∀ y : View, y.ram = x.ram → SlotModel.FsRun.Read.Source w y n)
    (ino : memLoad x.ram (0x123fec0+4) 32 = BitVec.ofNat 32 n)
    (kind : elfSrcKind x.ram 0x123fec0 ≠ 0)
    (size : elfSrcSize x.ram 0x123fec0 = inoSize x.ram n)
    (b : Body x n y) (pc : y.pc = 0x205ff6) (fields : Header.Fields (hdr x n))
    (fail : ∀ z, Failed x z → R z)
    (next : ∀ f, Ready 0x123fe00 0x123fec0 0x123fea8 x f → Body x n f → Tab x n f →
      ValidationTrack w i K D k f R) :
    ValidationTrack w i K D (tableCost x n k) y R := by
  have src0 := rs x rfl
  have nb : n < 256 := src0.bound
  have e0 : (0x123fe00 : Addr).toNat = 0x123fe00 := rfl
  have e1 : (0x123fea8 : Addr).toNat = 0x123fea8 := rfl
  have eph : (elfPhdrsAddr : Addr).toNat = 0x6295c0 := rfl
  have cv : Count.value y.ram = Count.value (hdr x n) := load_head b.head (by decide) (by decide)
  unfold tableCost
  by_cases rej : Count.rejects (Count.value (hdr x n)) = true
  · rw [ite_eq_left rej]
    refine ATrackS.bind (ATrackS.ofStack
      (SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Count.run pc) kf)
      fun z c => ?_
    have zpc : z.pc = 0x206198 := by rw [c.pc,cv,ite_eq_left rej]
    have bz : Body x n z := b.step h (by rw [c.mem]; exact Frame.refl _)
      ((c.regs 4 (by decide) (by decide)).trans b.sp) (c.regs 5 (by decide) (by decide))
      (c.regs 3 (by decide) (by decide)) (c.regs 13 (by decide) (by decide))
      (c.regs 15 (by decide) (by decide)) (by rw [c.mem]; exact b.present)
    exact ATrackS.weaken (failExitS kf h bz zpc) fun z' fz => fail z' fz
  rw [ite_eq_right rej]
  have ok : Count.rejects (Count.value y.ram) = false := by rw [cv]; simpa using rej
  obtain ⟨lo,hi⟩ := (Count.accepted_iff _).mp ok
  have lenB : tabLen x n ≤ 896 := by unfold tabLen; rw [← cv]; omega
  have st : Table.Stack 0x123fe00 y := ⟨by rw [b.sp]; decide,by decide,by decide⟩
  refine ATrackS.bind (ATrackS.ofStack (scertPresentX
    (SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Table.start st
      h.descriptor pc b.r15 lo hi) b.present) kf) fun t qp => ?_
  obtain ⟨q,pt⟩ := qp
  have keepT : Frame (keep 0x123fe00 0x123fea8) x.ram t.ram :=
    (b.kept h).trans (q.frame.mono fun p hp => by
      unfold keep outside scratch Window at hp; unfold Table.keep Window; omega)
  obtain ⟨kT,iT,sT⟩ := keep_rec keepT
  have hc := q.caller
  have offE : Table.startOff y.ram = tabOff x n := load_head b.head (by decide) (by decide)
  have lenE : Table.length y.ram = tabLen x n := by rw [Table.length,cv]; rfl
  rw [offE,lenE] at hc
  have szT : elfSrcSize t.ram 0x123fec0 = inoSize x.ram n := sT.trans size
  have k3 : t.regs[3] = y.regs[3] := q.regs 3 (by decide) (by decide)
  have k5 : t.regs[5] = y.regs[5] := q.regs 5 (by decide) (by decide)
  have k13 : t.regs[13] = y.regs[13] := q.regs 13 (by decide) (by decide)
  have k15 : t.regs[15] = y.regs[15] := q.regs 15 (by decide) (by decide)
  have fT : Frame Low y.ram t.ram := q.frame.mono fun p hp => by
    unfold Low Window at hp; unfold Table.keep Window; omega
  by_cases nofit : (inoSize x.ram n).toNat < (tabOff x n).toNat + tabLen x n
  ·
    have fit : ¬ ((tabOff x n).toNat + tabLen x n ≤ (inoSize x.ram n).toNat) := by omega
    rw [ite_eq_right fit]
    refine ATrackS.bind (ATrackS.ofStack (scertPresentX
      (SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Source.reject hc
        (by rw [szT]; omega)) pt) kf) fun z zp => ?_
    obtain ⟨rj,pz⟩ := zp
    refine ATrackS.bind (ATrackS.ofStack
      (SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Table.test rj.pc) kf)
      fun z2 tt => ?_
    have ax : z.regs[0] ≠ 0 := by rw [rj.ax]; decide
    have zpc : z2.pc = 0x206198 := by rw [tt.pc,ite_eq_right ax]
    have fr : Frame Low y.ram z2.ram := by
      rw [tt.mem]
      exact fT.trans (rj.frame.mono fun p hp => by
        unfold Low Window at hp; unfold Source.spill Window; omega)
    have bz : Body x n z2 := b.step h fr (by rw [tt.regs,rj.sp]; decide)
      (by rw [tt.regs]; exact (rj.regs 5 (by decide) (by decide)).trans k5)
      (by rw [tt.regs]; exact (rj.regs 3 (by decide) (by decide)).trans k3)
      (by rw [tt.regs]; exact (rj.regs 13 (by decide) (by decide)).trans k13)
      (by rw [tt.regs]; exact (rj.regs 15 (by decide) (by decide)).trans k15)
      (by rw [tt.mem]; exact pz)
    exact ATrackS.weaken (failExitS kf h bz zpc) fun z' fz => fail z' fz
  have fit : (tabOff x n).toNat + tabLen x n ≤ (inoSize x.ram n).toNat := by omega
  rw [ite_eq_left fit]
  have kindT : elfSrcKind t.ram 0x123fec0 ≠ 0#32 := by rw [kT]; exact kind
  refine ATrackS.bind (ATrackS.ofStack (scertPresentX
    (SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Source.ramfs hc kindT
      (by rw [szT]; exact fit)) pt) kf) fun u up => ?_
  obtain ⟨r,pu⟩ := up
  have keepU : Frame (keep 0x123fe00 0x123fea8) x.ram u.ram := by
    rw [r.mem]
    refine (keepT.trans (hc.savedFrame.mono fun p hp => ?_)).trans
      ((hc.calledFrame 0x2061ec).mono fun p hp => ?_)
    · unfold keep outside scratch Window at hp; unfold Source.spill Window; omega
    · unfold keep outside scratch Window at hp; unfold Window; omega
  have fU : Frame Low t.ram u.ram := by
    rw [r.mem]
    exact (hc.savedFrame.mono fun p hp => by
        unfold Low Window at hp; unfold Source.spill Window; omega).trans
      ((hc.calledFrame 0x2061ec).mono fun p hp => by unfold Low Window at hp; unfold Window; omega)
  have src : SlotModel.FsRun.Read.Source w u n :=
    SlotModel.FsRun.Read.Source.frameOutsideProcesses src0 (keep_source keepU)
  have sizeU : inoSize u.ram n = inoSize x.ram n := keep_size keepU nb
  have big : (inoSize x.ram n).toNat ≤ 0x800000 := src0.fs.size n nb
  have r6 : u.regs[6] = tabOff x n := r.si
  have cxn : u.regs[1].toNat = tabLen x n := by rw [r.cx]; exact addr_nat (by omega)
  have l : SlotModel.FsRun.Read.length u n = tabLen x n := by
    unfold SlotModel.FsRun.Read.length
    rw [sizeU,cxn,r6]
    omega
  have ceq : SlotModel.FsRun.Read.cost u n = readCost x n := by
    unfold readCost
    exact SlotModel.FsRun.Read.cost_congr' (by simp [r6,refView,View.put])
      (by simp [r.cx,refView,View.put]) (by simpa [refView] using sizeU) (by simpa [refView] using big)
      (by intro j hj; simpa [refView] using keep_blk keepU nb hj)
  rw [← ceq]
  have arg : u.regs[7].setWidth 32 = BitVec.ofNat 32 n := by
    rw [r.di,iT]
    have e : elfSrcIno x.ram 0x123fec0 = BitVec.ofNat 32 n := ino
    rw [e]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    omega
  have target : memLoad u.ram (0x123fdb0+72) 64 = 0x2061ec := by
    have := r.toCalled.fetch
    simpa using this
  refine ATrackS.bind (SlotModel.FsRun.Read.public_scratchTameS (C := i ≠ 0)
    (D := D) (J := SlotModel.UserCopy.Bulk.slotStores true i) hw src
    (s := 0x123fdb0) ⟨by decide,by decide⟩ r.ip (by rw [r.sp]; decide) arg (by decide) target r.dx
    (by decide) (by rw [cxn,eph]; omega) pu kf ?_) fun v post => ?_
  · intro j hj hk
    rw [l] at hj
    apply kelf _ hk
    rw [show bump j = BitVec.ofNat 64 j from rfl,addr_sum _ _ (by rw [eph]; omega),eph]
    omega
  have fV : Frame (SlotModel.FsRun.Read.outside 0x123fdb0 elfPhdrsAddr (tabLen x n)) u.ram v.ram := by
    rw [← l]; exact post.frame
  have vsp : v.regs[4] = 0x123fe00 := by rw [post.sp]; decide
  refine ATrackS.bind (ATrackS.ofStack
    (SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Source.readStatus post.pc vsp)
    kf) fun v2 st2 => ?_
  have v3 : v.regs[3] = bump (tabLen x n) := (post.regs 3 (by decide) (by decide)).trans r.bx
  have v0 : v.regs[0] = bump (tabLen x n) := by rw [post.ax,l]
  have ax2 : v2.regs[0] = 0 := by rw [st2.ax,ite_eq_left (v0.trans v3.symm)]
  have regs2 : KeepsRegs Source.scratch t.regs v2.regs :=
    KeepsRegs.trans r.regs (KeepsRegs.trans
      (post.regs.mono (by intro j hj; simp at hj; simp [Source.scratch]; omega))
      (st2.regs.mono (by intro j hj; simp at hj; simp [Source.scratch]; omega)))
  have ea : (0x123fdb0 : Addr).toNat = 0x123fdb0 := rfl
  have wv : Source.Words 0x123fe00 t v2.ram := by
    apply hc.wordsAfter
    rw [st2.mem]
    have cf := hc.calledFrame 0x2061ec
    rw [← r.mem] at cf
    refine (cf.mono fun p hp => ?_).trans (fV.mono fun p hp => ?_)
    · unfold Source.saved Window at hp; unfold Window; omega
    · unfold Source.saved Window at hp; unfold SlotModel.FsRun.Read.outside Window; omega
  refine ATrackS.bind (ATrackS.ofStack
    (SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Source.leave hc st2.pc st2.sp
      regs2 wv) kf) fun z ret => ?_
  have stz : Table.Stack 0x123fe00 z := ⟨ret.sp,by decide,by decide⟩
  have az : z.regs[0] = 0 := ret.ax.trans ax2
  have pz : Direct.Present z.ram := by
    rw [ret.mem,st2.mem]
    exact fun p hp => post.keep p (pu p hp)
  refine ATrackS.bind (ATrackS.ofStack (scertPresentX
    (SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Table.afterRead stz ret.pc az)
    pz) kf) fun f fp => ?_
  obtain ⟨ft,pf⟩ := fp
  have fZ : Frame (Table.keep 0x123fe00) v.ram f.ram := by
    have f4 := ft.frame
    rw [ret.mem,st2.mem] at f4
    exact f4
  have frF : Frame Low y.ram f.ram := by
    refine ((fT.trans fU).trans (fV.mono fun p hp => ?_)).trans (fZ.mono fun p hp => ?_)
    · unfold Low Window at hp; unfold SlotModel.FsRun.Read.outside Window; omega
    · unfold Low Window at hp; unfold Table.keep Window; omega
  have bf : Body x n f := b.step h frF (by rw [ft.sp]; decide)
    ((ft.regs 5 (by decide) (by decide)).trans ((ret.regs 5 (by decide) (by decide)).trans k5))
    ((ft.regs 3 (by decide) (by decide)).trans ((ret.regs 3 (by decide) (by decide)).trans k3))
    ((ft.regs 13 (by decide) (by decide)).trans ((ret.regs 13 (by decide) (by decide)).trans k13))
    ((ft.regs 15 (by decide) (by decide)).trans ((ret.regs 15 (by decide) (by decide)).trans k15))
    pf
  have cf : Count.value f.ram = Count.value (hdr x n) := load_head bf.head (by decide) (by decide)
  have e98 : (0x629598 : Addr).toNat = 0x629598 := rfl
  have ready : Ready 0x123fe00 0x123fec0 0x123fea8 x f := by
    refine ⟨ft.pc,ft.sp,by rw [bf.bp]; decide,bf.error,bf.r13,bf.r15,?_,?_,?_,bf.frame⟩
    · rw [ft.result]
      exact (ft.frame.load ⟨by decide,by decide,fun p lo hi => by
        unfold Table.keep Window; omega⟩).symm
    · have k14 := (ft.regs 14 (by decide) (by decide)).trans
        ((ret.regs 14 (by decide) (by decide)).trans q.count)
      rw [k14,cf,cv]
    · exact (Header.all_iff _).mpr ⟨(fields_head bf.head).mpr fields,by rw [cf]; simpa using rej⟩
  have tab : Tab x n f := by
    intro j hj
    have c := post.copied j (by rw [l]; exact hj)
    rw [r6] at c
    have ej : (elfPhdrsAddr + bump j).toNat = 0x6295c0 + j := by
      rw [show bump j = BitVec.ofNat 64 j from rfl,addr_sum _ _ (by rw [eph]; omega),eph]
    have hz : peek f.ram (elfPhdrsAddr + bump j) = peek v.ram (elfPhdrsAddr + bump j) :=
      fZ _ (by unfold Table.keep Window; omega)
    rw [hz,c,fileByte_frame (keep_blk keepU nb (by omega)) (keep_high keepU)]
  exact next f ready bf tab

end Kernel.Proofs.Direct.ProcRecovery.Validate
