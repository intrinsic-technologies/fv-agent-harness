import Kernel.Proofs.FamilyExecSlotValidateTable
import Kernel.Proofs.FamilyExecValidateScan

namespace Kernel.Proofs.Direct.ProcRecovery.Validate
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.ElfLoader Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.ProcRecovery.Load (refView)
open Kernel.Proofs.Direct.SlotModel.HighCert (ATrackS)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {i : Fin 16} {K D : Addr → Prop} {x y z f : View} {n : Nat}

theorem scanStageS (kf : ∀ p, K p → ¬ SlotModel.StackCopy.KStack p)
    (h : Caller 0x123fe00 0x201c12 0x123fec0 0x123fea8 x)
    (ready : Ready 0x123fe00 0x123fec0 0x123fea8 x f) (bf : Body x n f) (tab : Tab x n f)
    (ok : Count.rejects (Count.value (hdr x n)) = false) :
    ValidationTrack w i K D (finCost x n) f (Done x) := by
  obtain ⟨lo,hi⟩ := (Count.accepted_iff _).mp ok
  have lenB : tabLen x n ≤ 896 := by unfold tabLen; omega
  have fr := img_frame bf tab lenB
  have cvH : Count.value (img x n) = Count.value (hdr x n) :=
    load_head (img_head lenB) (by decide) (by decide)
  have cvF : Count.value f.ram = Count.value (img x n) := staged_head fr (by decide) (by decide)
  have enF : memLoad f.ram 0x629598 64 = memLoad (img x n) 0x629598 64 :=
    staged_head fr (by decide) (by decide)
  have szF : elfSrcSize f.ram 0x123fec0 = elfSrcSize (img x n) 0x123fec0 := by
    rw [img_src lenB]
    exact (keep_rec (bf.kept h)).2.2
  have hL : tabLen x n = 56 * (Count.value (img x n)).toNat := by rw [cvH]; rfl
  have small : (Count.value (img x n)).toNat ≤ 16 := by rw [cvH]; exact hi
  have costE : Scan.scanCostG 0x123fec0 f.ram = Scan.scanCostG 0x123fec0 (img x n) :=
    scanCost_eq fr hL small szF
  have stE : stops 0x123fec0 f.ram ↔ stops 0x123fec0 (img x n) := by
    have L896 : tabLen x n ≤ 896 := lenB
    have lp := loopG_eq fr L896 szF (Count.value (img x n)).toNat (by omega)
    have ac := accG_eq fr L896 szF (memLoad (img x n) 0x629598 64) (Count.value (img x n)).toNat
      (by omega)
    unfold stops
    rw [cvF,enF,lp,ac]
  have cnt : 1 ≤ (Count.value f.ram).toNat ∧ (Count.value f.ram).toNat ≤ 16 := by
    rw [cvF,cvH]; exact ⟨lo,hi⟩
  have run := runGKS h ready cnt
  rw [costE] at run
  unfold finCost
  refine branchS (c := stops 0x123fec0 (img x n))
    (P := fun z => Frame (Scan.outside 0x123fe00) f.ram z.ram ∧ Scan.ScanRejected 0x123fe00 0x123fea8 z)
    (Q := fun z => Frame (Scan.outside 0x123fe00) f.ram z.ram ∧
      ∃ acc, Scan.Complete 0x123fe00 0x123fec0 0x123fea8 f.regs[0] (Count.value f.ram) acc z)
    (ATrackS.weaken (ATrackS.ofStack run kf) fun z q => ?_)
    (fun z q => ?_) (fun z q => ?_)
  · rcases q with ⟨fz,(⟨ns,c⟩ | ⟨sp,r⟩)⟩
    · exact .inr ⟨⟨fz,c⟩,fun s' => ns (stE.mpr s')⟩
    · exact .inl ⟨⟨fz,r⟩,stE.mp sp⟩
  ·
    obtain ⟨fz,r⟩ := q
    have e0 : (0x123fe00 : Addr).toNat = 0x123fe00 := rfl
    have e104 : ((0x123fe00 : Addr) + 104).toNat = 0x123fe68 := by decide
    have words : UserCopy.Words (0x123fe00+104) 0x201c12 x z.ram :=
      UserCopy.Words.frame bf.words h.saved (fz.mono fun p hp => by
        unfold Window at hp; unfold Scan.outside Window; omega)
    refine ATrackS.weaken (ATrackS.ofStack
      (SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Validate.leave h r.pc
        r.sp words) kf) fun u t => .inl ?_
    refine ⟨t.pc,by rw [t.sp]; decide,t.bx,t.bp,t.r12,t.r13,t.r14,t.r15,t.ax.trans r.error,?_⟩
    rw [t.mem]
    have e1 : (0x123fea8 : Addr).toNat = 0x123fea8 := rfl
    exact (bf.kept h).trans (fz.mono fun p hp => by
      unfold keep outside scratch Window at hp; unfold Scan.outside Window; omega)
  ·
    obtain ⟨fz,acc,c⟩ := q
    exact ATrackS.weaken (ATrackS.ofStack
      (SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Validate.finishFrom h ready
        fz c) kf) fun u t => .inr t

open Classical in
theorem validateS (hw : valid w) (kf : ∀ p, K p → ¬ SlotModel.StackCopy.KStack p)
    (kelf : ∀ p, K p → ¬ (0x629580 ≤ p.toNat ∧ p.toNat < 0x629940))
    (h : Caller 0x123fe00 0x201c12 0x123fec0 0x123fea8 x)
    (rs : ∀ y : View, y.ram = x.ram → SlotModel.FsRun.Read.Source w y n)
    (ino : memLoad x.ram (0x123fec0+4) 32 = BitVec.ofNat 32 n)
    (kind : elfSrcKind x.ram 0x123fec0 ≠ 0)
    (size : elfSrcSize x.ram 0x123fec0 = inoSize x.ram n) (back : Direct.Present x.ram) :
    ValidationTrack w i K D (validateCost x n) x (Done x) := by
  have e0 : (0x123fe00 : Addr).toNat = 0x123fe00 := rfl
  have e1 : (0x123fea8 : Addr).toNat = 0x123fea8 := rfl
  unfold validateCost
  by_cases sm : (elfSrcSize x.ram 0x123fec0).toNat < 64
  ·
    rw [ite_eq_left sm]
    refine ATrackS.weaken (ATrackS.ofStack
      (SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Validate.small h sm) kf)
      fun z q => .inl ?_
    obtain ⟨ax,mem,y,_,r⟩ := q
    refine ⟨r.pc,by rw [r.sp]; decide,r.bx,r.bp,r.r12,r.r13,r.r14,r.r15,ax,?_⟩
    rw [mem]
    exact h.savedFrame.mono fun p hp => by
      unfold keep outside scratch Window at hp; unfold Window; omega
  rw [ite_eq_right sm]
  have len : 64 ≤ (elfSrcSize x.ram 0x123fec0).toNat := by omega
  refine branchS (c := Header.Fields (hdr x n))
    (P := fun y => Body x n y ∧ y.pc = 0x205ff6 ∧ Header.Fields (hdr x n))
    (Q := fun y => Body x n y ∧ y.pc = 0x206198)
    (ATrackS.weaken (checkHeadS hw kf kelf h rs ino kind size len back)
      fun y q => ?_) (fun y q => ?_) (fun y q => ?_)
  · rcases q with ⟨b,p,f⟩ | ⟨b,p,f⟩
    · exact .inl ⟨⟨b,p,f⟩,f⟩
    · exact .inr ⟨⟨b,p⟩,f⟩
  · exact tableStageS hw kf kelf h rs ino kind size q.1 q.2.1 q.2.2 (fun z fz => .inl fz)
      fun f ready bf tab => scanStageS kf h ready bf tab (by
        have m := ((Header.all_iff _).mp ready.magic).2
        have cv : Count.value f.ram = Count.value (hdr x n) :=
          load_head bf.head (by decide) (by decide)
        rw [cv] at m
        exact m)
  · exact ATrackS.weaken (failExitS kf h q.1 q.2) fun z fz => .inl fz

theorem validateExecS {rs : Direct.ProcessRun.Regs} {m : Ram} (hw : valid w)
    (kf : ∀ p, K p → ¬ SlotModel.StackCopy.KStack p)
    (kelf : ∀ p, K p → ¬ (0x629580 ≤ p.toNat ∧ p.toNat < 0x629940))
    (at' : SlotModel.ProcessRun.ExecPre.AtValidate rs m n x)
    (src : ∀ y : View, y.ram = x.ram → SlotModel.FsRun.Read.Source w y n)
    (size : elfSrcSize x.ram 0x123fec0 = inoSize x.ram n) (back : Direct.Present x.ram) :
    ValidationTrack w i K D (validateCost x n) x (ExecReturned rs x) := by
  have h : Caller 0x123fe00 0x201c12 0x123fec0 0x123fea8 x :=
    Caller.execve at'.pc at'.sp at'.ret at'.src at'.info
  have ino : memLoad x.ram (0x123fec0+4) 32 = BitVec.ofNat 32 n := by simpa using at'.inode
  have kind : elfSrcKind x.ram 0x123fec0 ≠ 0 := by
    unfold elfSrcKind
    rw [at'.kind]
    decide
  exact ATrackS.weaken (validateS hw kf kelf h src ino kind size back)
    fun z d => d.exec at'

end Kernel.Proofs.Direct.ProcRecovery.Validate
