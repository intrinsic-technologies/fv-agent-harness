import Kernel.Proofs.ProcessFilesListCheck
import Kernel.Proofs.ProcessFilesPaths

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Listing
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Guarantees Kernel.Spec.Execution
open ProcessView.Files (Candidate Inode generation parent inode)
open SlotModel (KernelHandler KernelState)
open SlotModel.FsRun.FamilyFiles
open RunGuardCold.Fresh (SegEnd)
open Kernel.Proofs.KernelObjects.Ramfs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def Segment (x : View) (Q : View → Prop) : Prop :=
  ∀ ⦃w e sig b k a⦄, KernelHandler w e sig → SlotModel.Ready w e a → KernelState a →
    Matches x (view a) → ∃ cost, Plan w e sig b cost k a fun t c =>
      SegEnd w e sig b k a t c ∧ ∃ y, Q y ∧ Matches y (view c)

variable {x y z : View} {Q R : View → Prop} {cost : Nat}

theorem Segment.leaf (proof : SlotModel.SysTransition.Driver.Framed.FilePC.Proof cost x Q) : Segment x Q := by
  intro w e sig b k a handler rd kc mt
  exact ⟨_,followFrom handler rd kc proof mt⟩

theorem Segment.done (hit : Q x) : Segment x Q :=
  Segment.leaf (cost := 0) (.done hit)

theorem Segment.bind (path : Segment x Q) (next : ∀ y, Q y → Segment y R) :
    Segment x R := by
  intro w e sig b k a handler rd kc mt
  obtain ⟨_,front⟩ := path (b := b) (k := k) handler rd kc mt
  apply continueWith front
  rintro u c ⟨one,y,hq,rel⟩
  obtain ⟨len,back⟩ := next y hq (b := b) (k := u) handler one.ready one.kernel rel
  refine ⟨len,Resume.PlanCost.weaken back ?_⟩
  rintro _ _ ⟨two,rest⟩
  exact ⟨one.trans two,rest⟩

theorem Segment.weaken (path : Segment x Q) (sub : ∀ y, Q y → R y) : Segment x R :=
  path.bind fun y hit => Segment.done (sub y hit)

structure Saved (x y : View) : Prop where
  ram : y.ram = x.ram
  dir : y.regs[14] = x.regs[14]
  pos : y.regs[12] = x.regs[12]

omit [Kernel.Proofs.NetworkConfig] in
theorem Saved.trans (a : Saved x y) (b : Saved y z) : Saved x z :=
  ⟨b.ram.trans a.ram,b.dir.trans a.dir,b.pos.trans a.pos⟩

def Best (m : Ram) (dir : Inode) (pos i : Nat) (r : BitVec 32) : Prop :=
  (r = 0xffffffff ∧ ∀ v : Inode, v.val < i → ¬ Candidate m dir pos v) ∨
    ∃ u : Inode, r = BitVec.ofNat 32 u.val ∧ Candidate m dir pos u ∧
      ∀ v : Inode, v.val < i → Candidate m dir pos v →
        (generation m u).toNat ≤ (generation m v).toNat

variable {m n : Ram} {dir u v : Inode} {pos i : Nat} {r : BitVec 32}

omit [Kernel.Proofs.NetworkConfig] in
theorem Best.first : Best m dir pos 1 0xffffffff := by
  refine .inl ⟨rfl,?_⟩
  intro v small hit
  exact hit.1 (Fin.ext (show v.val = 0 by omega))

omit [Kernel.Proofs.NetworkConfig] in
theorem Best.reject (best : Best m dir pos u.val r) (miss : ¬ Candidate m dir pos u) :
    Best m dir pos (u.val+1) r := by
  have earlier (v : Inode) (lt : v.val < u.val+1) (c : Candidate m dir pos v) :
      v.val < u.val := by
    have ne : v.val ≠ u.val := fun eq => miss ((Fin.ext eq : v = u) ▸ c)
    omega
  rcases best with ⟨eq,no⟩ | ⟨q,eq,okay,minimal⟩
  · exact .inl ⟨eq,fun v lt c => no v (earlier v lt c) c⟩
  · exact .inr ⟨q,eq,okay,fun v lt c => minimal v (earlier v lt c) c⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Best.insert (d : Candidate m dir pos v)
    (le : (generation m v).toNat ≤ (generation m u).toNat)
    (prev : ∀ w : Inode, w.val < u.val → Candidate m dir pos w →
      (generation m v).toNat ≤ (generation m w).toNat) :
    Best m dir pos (u.val+1) (BitVec.ofNat 32 v.val) := by
  refine .inr ⟨v,rfl,d,?_⟩
  intro w lt h
  by_cases eq : w.val = u.val
  · rw [show w = u from Fin.ext eq]; exact le
  · exact prev w (by omega) h

omit [Kernel.Proofs.NetworkConfig] in
theorem readId (fr : Frame FsRun.Metadata m n) (u : Inode) :
    inoId n u.val = generation m u := by
  rw [generation_read]
  exact ((MetaAgree.of_agreeOn (FsRun.metadata_agreement fr)
    (by simp [Kernel.Proofs.SymbolRegions.ramfsInvSupport])).id u.isLt).symm

omit [Kernel.Proofs.NetworkConfig] in
theorem eligible (fr : Frame FsRun.Metadata m n) (nz : u ≠ 0) {a : Addr}
    (hd : a.toNat = dir.val) :
    Candidate m dir pos u ↔ inoId n u.val ≠ 0 ∧ inoNlink n u.val ≠ 0 ∧
      inoParent n u.val = a.setWidth 32 ∧ pos < (inoId n u.val).toNat := by
  have hdr := MetaAgree.of_agreeOn (FsRun.metadata_agreement fr) (by simp [Kernel.Proofs.SymbolRegions.ramfsInvSupport])
  have par : inoParent m u.val = inoParent n u.val := hdr.ino _ u.isLt 24 32 (by decide)
  have lnk : inoNlink m u.val = inoNlink n u.val := hdr.ino _ u.isLt 28 32 (by decide)
  have narrow : (a.setWidth 32).toNat = dir.val := by
    rw [BitVec.toNat_setWidth,hd,Nat.mod_eq_of_lt (by omega)]
  rw [readId fr u,← par,← lnk,← nlink_read]
  unfold Candidate
  rw [parent_read]
  constructor
  · rintro ⟨_,p,l,gt⟩
    refine ⟨?_,fun eq => l (UInt32.toBitVec_inj.mp eq),BitVec.eq_of_toNat_eq (p.trans narrow.symm),gt⟩
    intro eq
    rw [eq] at gt
    exact Nat.not_lt_zero _ gt
  · rintro ⟨_,l,p,gt⟩
    exact ⟨nz,by rw [p,narrow],fun eq => l (congrArg UInt32.toBitVec eq),gt⟩

end Kernel.Proofs.Direct.ProcessFiles.Listing
