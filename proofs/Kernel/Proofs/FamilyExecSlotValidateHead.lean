import Kernel.Proofs.FamilyExecSlotValidateCore
import Kernel.Proofs.FamilyExecValidateScratch
import Kernel.Proofs.FamilyExecValidateHead
import Kernel.Proofs.RoleLoaderValidateCheck

namespace Kernel.Proofs.Direct.ProcRecovery.Validate
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.ElfLoader Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.ProcRecovery.Load (refView)
open Kernel.Proofs.Direct.SlotModel.HighCert (ATrackS)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {i : Fin 16} {K D : Addr → Prop} {x y z f : View} {n : Nat}

theorem headReadS (hw : valid w) (kf : ∀ p, K p → ¬ SlotModel.StackCopy.KStack p)
    (kelf : ∀ p, K p → ¬ (0x629580 ≤ p.toNat ∧ p.toNat < 0x629940))
    (h : Caller 0x123fe00 0x201c12 0x123fec0 0x123fea8 x)
    (rs : ∀ y : View, y.ram = x.ram → SlotModel.FsRun.Read.Source w y n)
    (ino : memLoad x.ram (0x123fec0+4) 32 = BitVec.ofNat 32 n)
    (kind : elfSrcKind x.ram 0x123fec0 ≠ 0)
    (size : elfSrcSize x.ram 0x123fec0 = inoSize x.ram n)
    (len : 64 ≤ (elfSrcSize x.ram 0x123fec0).toNat) (back : Direct.Present x.ram) :
    ValidationTrack w i K D (headCost x n) x (HeadRead x n) := by
  unfold headCost
  have src0 := rs x rfl
  have nb : n < 256 := src0.bound
  refine (ATrackS.ofStack
    (SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Validate.enter h len) kf).bind
    fun y a => ?_
  refine (ATrackS.ofStack
    (SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Validate.ramfsArgs h a kind)
    kf).bind fun t r => ?_
  have fr : Frame (fun p => ¬ Window 0x123fe10 16 p ∧ ¬ Window 0x123fe68 48 p) x.ram t.ram := by
    refine (h.savedFrame.mono fun p hp => ?_).trans ((r.toNested.frame h).mono fun p hp => ?_)
    · exact hp.2
    · exact hp.1
  have outside : ∀ p : Addr, (p.toNat < 0x123fe10 ∨ 0x123fe98 ≤ p.toNat) →
      ¬ Window 0x123fe10 16 p ∧ ¬ Window 0x123fe68 48 p := by
    intro p hp
    unfold Window
    omega
  have src : SlotModel.FsRun.Read.Source w t n := by
    apply SlotModel.FsRun.Read.Source.frameOutsideProcesses src0
    refine fr.mono fun p hp => outside p ?_
    rcases hp with hp | ⟨lo,hi⟩ | ⟨lo,hi⟩ | pool
    · unfold Window at hp; omega
    · omega
    · omega
    · have := Nat.le_trans
        (show 2^32 ≤ Kernel.Spec.Layout.c6iMetalLayout.ramfsPool.base.toNat by decide) pool.1
      omega
  have ia := inodeAddr_toNat nb
  have sizeT : inoSize t.ram n = inoSize x.ram n := by
    have e : (inodeAddr n + 8).toNat = 0x222ae0 + 8296*n + 8 := by
      rw [show (8 : Addr) = BitVec.ofNat 64 8 from rfl,addr_sum _ _ (by rw [ia]; omega),ia]
    unfold inoSize
    apply fr.load
    exact ⟨by rw [e]; omega,by rw [e]; omega,fun p lo hi => outside p (.inl (by omega))⟩
  have blkT : ∀ j, j < 2048 → inoBlk t.ram n j = inoBlk x.ram n j := by
    intro j hj
    have ba := blkAddr_toNat nb hj
    unfold inoBlk
    apply fr.load
    exact ⟨by rw [ba]; omega,by rw [ba]; omega,fun p lo hi => outside p (.inl (by omega))⟩
  have big : (inoSize x.ram n).toNat ≤ 0x800000 := src0.fs.size n nb
  have r6 : t.regs[6] = 0 := r.si
  have r1 : t.regs[1] = 64 := r.cx
  have ceq : SlotModel.FsRun.Read.cost t n = SlotModel.FsRun.Read.cost (refView x 0 64) n :=
    SlotModel.FsRun.Read.cost_congr' (by simp [r6,refView,View.put]) (by simp [r1,refView,View.put])
      (by simpa [refView] using sizeT) (by simpa [refView] using big)
      (by intro j hj; simpa [refView] using blkT j hj)
  rw [← ceq]
  have backT : Direct.Present t.ram := by
    rw [r.mem]
    unfold initial UserCopy.saved
    repeat apply SlotModel.ProcessRun.present_store
    exact back
  have target : memLoad t.ram (0x123fdd0+72) 64 = 0x205f42 := by
    have := r.toNested.fetch
    simpa using this
  have arg : t.regs[7].setWidth 32 = BitVec.ofNat 32 n := by
    rw [r.di]
    have e : elfSrcIno x.ram 0x123fec0 = BitVec.ofNat 32 n := ino
    rw [e]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    omega
  have l64 : SlotModel.FsRun.Read.length t n = 64 := by
    unfold SlotModel.FsRun.Read.length
    rw [r6,r1,sizeT,← size]
    have h0 : (0 : Addr).toNat = 0 := rfl
    have h64 : (64 : Addr).toNat = 64 := rfl
    omega
  refine (SlotModel.FsRun.Read.public_scratchTameS (C := i ≠ 0) (D := D)
    (J := SlotModel.UserCopy.Bulk.slotStores true i) hw src
    (s := 0x123fdd0) ⟨by decide,by decide⟩ r.pc (by rw [r.sp]; decide) arg (by decide) target r.dx
    (by decide) (by rw [r1]; decide) backT kf ?_).bind fun u post => ?_
  · intro j hj hk
    rw [l64] at hj
    apply kelf _ hk
    unfold bump
    rw [show (elfEhdrAddr : Addr) = 0x629580 from rfl,addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
    simp only [BitVec.reduceToNat]
    omega
  have ax : u.regs[0] = 64 := by rw [post.ax,l64]; rfl
  have ret := SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Validate.readStatus post.pc
  rw [ite_eq_left ax] at ret
  refine (ATrackS.ofStack ret kf).weaken ?_
  rintro z ⟨zp,zr,zm⟩
  rw [ite_eq_left ax] at zp
  have keep (k : Nat) (hk : k < 32) (free : k ∉ [0,1,2,4,6,7]) : z.regs[k] = t.regs[k] := by
    rw [zr]; exact post.regs k hk free
  have fr2 : Frame (fun p => ¬ Window 0x123fd80 0x118 p ∧ ¬ Window 0x629580 64 p) t.ram z.ram := by
    rw [zm]
    refine post.frame.mono fun p hp => ?_
    unfold SlotModel.FsRun.Read.outside
    rw [l64]
    unfold Window at *
    simp only [BitVec.reduceToNat,elfEhdrAddr] at *
    omega
  have frAll : Frame (fun p => ¬ Window 0x123fd80 0x118 p ∧ ¬ Window 0x629580 64 p) x.ram z.ram := by
    refine (fr.mono fun p hp => ?_).trans fr2
    unfold Window at *
    omega
  refine ⟨zp,?_,?_,?_,?_,?_,?_,frAll,?_,?_,?_⟩
  · rw [zr,post.sp]; decide
  · rw [keep 5 (by decide) (by decide),r.bp]; decide
  · rw [keep 3 (by decide) (by decide),r.error]
  · rw [keep 13 (by decide) (by decide),r.r13]
  · rw [keep 15 (by decide) (by decide),r.r15]
  · intro j hj
    have c := post.copied j (by rw [l64]; exact hj)
    rw [r6] at c
    have h0 : (0 : Addr).toNat = 0 := rfl
    rw [h0,Nat.zero_add] at c
    rw [zm]
    refine c.trans (congrArg some (fileByte_frame ?_ ?_))
    · exact blkT _ (by omega)
    · intro p hp
      exact fr p (outside p (.inr (by omega)))
  · have w0 := h.words
    refine UserCopy.Words.frame w0 h.saved ?_
    have f1 : Frame (Table.keep 0x123fe00) (initial 0x123fe00 x) t.ram := r.toNested.frame h
    have f2 : Frame (SlotModel.FsRun.Read.outside 0x123fdd0 elfEhdrAddr
        (SlotModel.FsRun.Read.length t n)) t.ram z.ram := by rw [zm]; exact post.frame
    have e104 : ((0x123fe00 : Addr) + 104).toNat = 0x123fe68 := by decide
    have e0 : (0x123fe00 : Addr).toNat = 0x123fe00 := rfl
    have e1 : (0x123fdd0 : Addr).toNat = 0x123fdd0 := rfl
    have e2 : (elfEhdrAddr : Addr).toNat = 0x629580 := rfl
    refine (f1.mono fun p hp => ?_).trans (f2.mono fun p hp => ?_)
    · unfold Table.keep Window at *
      omega
    · unfold SlotModel.FsRun.Read.outside
      rw [l64]
      unfold Window at *
      omega
  · have f1 : Frame (Table.keep 0x123fe00) (initial 0x123fe00 x) t.ram := r.toNested.frame h
    have f2 : Frame (SlotModel.FsRun.Read.outside 0x123fdd0 elfEhdrAddr
        (SlotModel.FsRun.Read.length t n)) t.ram z.ram := by rw [zm]; exact post.frame
    have e0 : (0x123fe00 : Addr).toNat = 0x123fe00 := rfl
    have e1 : (0x123fdd0 : Addr).toNat = 0x123fdd0 := rfl
    have e2 : (elfEhdrAddr : Addr).toNat = 0x629580 := rfl
    refine (f1.mono fun p hp => ?_).trans (f2.mono fun p hp => ?_)
    · unfold preserved scratch Window at hp
      unfold Table.keep Window
      omega
    · unfold preserved scratch Window at hp
      unfold SlotModel.FsRun.Read.outside
      rw [l64]
      unfold Window
      omega
  · rw [zm]
    exact fun p hp => post.keep p (backT p hp)

theorem failExitS (kf : ∀ p, K p → ¬ SlotModel.StackCopy.KStack p)
    (h : Caller 0x123fe00 0x201c12 0x123fec0 0x123fea8 x) (b : Body x n y)
    (pc : y.pc = 0x206198) : ValidationTrack w i K D 9 y (Failed x) := by
  refine (ATrackS.ofStack
    (SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Validate.leave h pc
      (by rw [b.sp]; decide) b.words) kf).weaken fun z r => ?_
  refine ⟨r.pc,by rw [r.sp]; decide,r.bx,r.bp,r.r12,r.r13,r.r14,r.r15,r.ax.trans b.error,?_⟩
  rw [r.mem]
  exact b.kept h

theorem checkHeadS (hw : valid w) (kf : ∀ p, K p → ¬ SlotModel.StackCopy.KStack p)
    (kelf : ∀ p, K p → ¬ (0x629580 ≤ p.toNat ∧ p.toNat < 0x629940))
    (h : Caller 0x123fe00 0x201c12 0x123fec0 0x123fea8 x)
    (rs : ∀ y : View, y.ram = x.ram → SlotModel.FsRun.Read.Source w y n)
    (ino : memLoad x.ram (0x123fec0+4) 32 = BitVec.ofNat 32 n)
    (kind : elfSrcKind x.ram 0x123fec0 ≠ 0)
    (size : elfSrcSize x.ram 0x123fec0 = inoSize x.ram n)
    (len : 64 ≤ (elfSrcSize x.ram 0x123fec0).toNat) (back : Direct.Present x.ram) :
    ValidationTrack w i K D (checkCost x n) x (fun y =>
      Body x n y ∧ y.pc = 0x205ff6 ∧ Header.Fields (hdr x n) ∨
      Body x n y ∧ y.pc = 0x206198 ∧ ¬ Header.Fields (hdr x n)) := by
  unfold checkCost
  refine ATrackS.bind (headReadS hw kf kelf h rs ino kind size len back)
    fun y hr => ?_
  have fr := hr.head
  have run := SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Header.run hr.pc
  rw [cost_head fr] at run
  refine (ATrackS.ofStack run kf).weaken fun z post => ?_
  have b := hr.body.same post.regs post.ram
  have fe := fields_head fr
  rcases post.pc with p | p
  · exact .inl ⟨b,p,fe.mp (post.success.mp p)⟩
  · refine .inr ⟨b,p,fun f => ?_⟩
    have q := post.success.mpr (fe.mpr f)
    rw [p] at q
    exact absurd q (by decide)

end Kernel.Proofs.Direct.ProcRecovery.Validate
