import Kernel.Proofs.ProcessFileRegularLiveEditDetach
import Kernel.Proofs.ProcessFilesRenameData

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Child
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Registry.PC
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

def EmptyFrom (m : Ram) (t n : Nat) : Prop :=
  ∀ j, n ≤ j → j < 256 → inoId m j ≠ 0 → inoNlink m j ≠ 0 →
    (inoParent m j).toNat ≠ t

theorem scan {n : Nat} (m : Ram) (t fuel : Nat)
    (stop : n + fuel = 256) (hi : n < 256) :
    ∃ cost, ∃ flag : BitVec 8, (flag = 0 ∨ flag = 1) ∧ (flag = 0 → EmptyFrom m t n) ∧
      ∀ base x, Cursor base m t n x → x.pc = 0x204940 → x.regs[1].setWidth 8 = 1 →
      PhysicalJournal.Cert cost x (fun y =>
        y.pc = 0x204951 ∧ y.regs[1].setWidth 8 = flag ∧ Inner base m t y) := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    by_cases hit : inoId m n ≠ 0 ∧ inoNlink m n ≠ 0 ∧ (inoParent m n).toNat = t
    · obtain ⟨id,link,up⟩ := hit
      have parent : inoParent m n = BitVec.ofNat 32 t := by rw [← up,ofNatToNat]
      refine ⟨2+(2+2),1,.inr rfl,fun eq => absurd eq (by decide),
        fun base x h pc cl => (h.idTest pc hi).bind ?_⟩
      rintro y ⟨ypc,yregs,yram⟩
      have hy := h.same yregs yram
      refine (hy.linkTest (ypc.trans (ite_eq_right id)) hi).bind ?_
      rintro z ⟨zpc,zregs,zram⟩
      have hz := hy.same zregs zram
      refine (hz.parentTest (zpc.trans (ite_eq_right link)) hi).weaken ?_
      rintro u ⟨upc,uregs,uram⟩
      exact ⟨upc.trans (ite_eq_left parent),by rw [uregs,zregs,yregs]; exact cl,
        (hz.same uregs uram).inner⟩
    have extend (tail : EmptyFrom m t (n+1)) : EmptyFrom m t n := by
      intro j lo hj live linked eq
      by_cases same : j = n
      · subst j
        exact hit ⟨live,linked,eq⟩
      exact tail j (by omega) hj live linked eq
    obtain ⟨cost,next,whereTo,run⟩ := probe m t hi
    rcases whereTo with found | skip
    · refine ⟨cost,1,.inr rfl,fun eq => absurd eq (by decide),
        fun base x h pc cl => (run base x h pc).weaken ?_⟩
      rintro y ⟨ip,regs,ram⟩
      exact ⟨ip.trans found,by rw [regs,cl],(h.same regs ram).inner⟩
    have step : ∀ base x, Cursor base m t n x → x.pc = 0x204940 →
        PhysicalJournal.Cert (cost+7) x (fun y =>
          y.pc = (if n+1 = 256 then 0x204951 else 0x204940) ∧
          y.regs[1].setWidth 8 = (if n+1 = 256 then 0 else 1) ∧ Cursor base m t (n+1) y) := by
      intro base x h pc
      refine (run base x h pc).bind (m := 7) ?_
      rintro y ⟨ip,regs,ram⟩
      exact (h.same regs ram).advance (ip.trans skip) hi
    by_cases last : n+1 = 256
    · refine ⟨cost+7,0,.inl rfl,fun _ => extend (by intro j a b; omega),
        fun base x h pc _ => (step base x h pc).weaken ?_⟩
      rintro y ⟨ip,flag,c⟩
      exact ⟨ip.trans (ite_eq_left last),flag.trans (ite_eq_left last),c.inner⟩
    obtain ⟨tail,flag,hf,empty,rest⟩ := ih (n := n+1) (by omega) (by omega)
    refine ⟨cost+7+tail,flag,hf,fun zero => extend (empty zero),
      fun base x h pc _ => (step base x h pc).bind (m := tail) ?_⟩
    rintro y ⟨ip,cl,c⟩
    exact rest base y c (ip.trans (ite_eq_right last)) (cl.trans (ite_eq_right last))

end Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Child

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open ProcessView.Files (Inode)
open SlotModel.FsRun.Rename
set_option autoImplicit false

theorem renameEmpty {m : Ram} {t : Inode}
    (old : Parents m) (nonroot : t ≠ 0)
    (empty : ∀ u : Inode, u ≠ 0 → inoId (Child.callRam m) u.val ≠ 0 →
      inoNlink (Child.callRam m) u.val ≠ 0 →
      (inoParent (Child.callRam m) u.val).toNat ≠ t.val) :
    ∀ u : Inode, DirTag m u → (inoParent m u.val).toNat ≠ t.val := by
  have same : Trace.Unchanged m (Child.callRam m) := .inr rfl
  apply noDirectoryChild old nonroot
  intro u nz _ live linked
  have f := Fields.table same.table u.isLt
  have up : inoParent m u.val = inoParent (Child.callRam m) u.val := f 24 32 (by decide)
  rw [up]
  exact empty u nz (by rw [← f.id]; exact live) (by rw [← f.links]; exact linked)

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
