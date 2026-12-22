import Kernel.Proofs.FamilyPathsRemoveEmpty
import Kernel.Proofs.ProcessFileRegularLiveEditDetach

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.KernelObjects.Ramfs (inoId inoNlink inoParent)
open Kernel.Proofs.Registry.PC
open Kernel.Spec.Guarantees.ProcessView.Files (Inode)
open ProcessFiles.Regular.Holders (DirTag)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {i : Fin 16} {rs : Regs} {m : Ram} {x : View} {j n : Nat}

private def NoChild (m : Ram) (j n : Nat) : Prop :=
  inoId m n ≠ 0 → inoNlink m n ≠ 0 → (inoParent m n).toNat ≠ j

private theorem probeChild (i : Fin 16) (rs : Regs) (m : Ram) (j : Nat) (hi : n < 256) :
    ∃ cost, ∃ next : Addr, (next = 0x2048c1 ∨ next = 0x204890 ∧ NoChild m j n) ∧
      ∀ x, Cursor i rs m j n x → x.pc = 0x2048b0 →
      PhysicalJournal.Cert cost x (fun y => y.pc = next ∧ y.regs = x.regs ∧ y.ram = x.ram) := by
  by_cases free : inoId m n = 0
  · refine ⟨2,0x204890,.inr ⟨rfl,fun nz => (nz free).elim⟩,fun x h pc => (h.idTest pc hi).weaken ?_⟩
    rintro y ⟨ip,regs,ram⟩
    exact ⟨ip.trans (ite_eq_left free),regs,ram⟩
  have first : ∀ x, Cursor i rs m j n x → x.pc = 0x2048b0 →
      PhysicalJournal.Cert (2+2) x (fun y =>
        y.pc = (if inoNlink m n = 0 then 0x204890 else 0x2048bc) ∧
        y.regs = x.regs ∧ y.ram = x.ram) := by
    intro x h pc
    refine (h.idTest pc hi).bind (m := 2) ?_
    rintro y ⟨ip,regs,ram⟩
    refine ((h.same regs ram).linkTest (ip.trans (ite_eq_right free)) hi).weaken ?_
    rintro z ⟨rip,r,s⟩
    exact ⟨rip,r.trans regs,s.trans ram⟩
  by_cases gone : inoNlink m n = 0
  · refine ⟨4,0x204890,.inr ⟨rfl,fun _ nz => (nz gone).elim⟩,fun x h pc => (first x h pc).weaken ?_⟩
    rintro y ⟨ip,regs,ram⟩
    exact ⟨ip.trans (ite_eq_left gone),regs,ram⟩
  refine ⟨4+2,if inoParent m n = BitVec.ofNat 32 j then 0x2048c1 else 0x204890,
    ?_,fun x h pc => (first x h pc).bind (m := 2) ?_⟩
  · split
    · exact .inl rfl
    next ne =>
      refine .inr ⟨rfl,?_⟩
      intro _ _ eq
      apply ne
      rw [← eq,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rintro y ⟨ip,regs,ram⟩
  refine ((h.same regs ram).parentTest (ip.trans (ite_eq_right gone)) hi).weaken ?_
  rintro z ⟨rip,r,s⟩
  exact ⟨rip,r.trans regs,s.trans ram⟩

private theorem scanChildren (i : Fin 16) (rs : Regs) (m : Ram) (j fuel : Nat)
    (stop : n + fuel = 256) (hi : n < 256) :
    ∃ cost, ∃ flag : BitVec 8,
      (flag &&& 1 = 0 → ∀ u, n ≤ u → u < 256 → NoChild m j u) ∧
      ∀ x, Cursor i rs m j n x → x.pc = 0x2048b0 →
      x.regs[2].setWidth 8 = 1 → PhysicalJournal.Cert cost x (fun y =>
        y.pc = 0x2048c1 ∧ y.regs[2].setWidth 8 = flag ∧ Selected .rmdir i rs m j y) := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨cost,next,whereTo,run⟩ := probeChild i rs m j hi
    rcases whereTo with hit | ⟨skip,miss⟩
    · refine ⟨cost,1,fun h => ((by decide : ¬ ((1#8) &&& 1 = 0)) h).elim,fun x h pc dl => (run x h pc).weaken ?_⟩
      rintro y ⟨ip,regs,ram⟩
      exact ⟨ip.trans hit,by rw [regs,dl],(h.same regs ram).sel⟩
    have step : ∀ x, Cursor i rs m j n x → x.pc = 0x2048b0 →
        PhysicalJournal.Cert (cost+7) x (fun y =>
          y.pc = (if n+1 = 256 then 0x2048c1 else 0x2048b0) ∧
          y.regs[2].setWidth 8 = (if n+1 = 256 then 0 else 1) ∧ Cursor i rs m j (n+1) y) := by
      intro x h pc
      refine (run x h pc).bind (m := 7) ?_
      rintro y ⟨ip,regs,ram⟩
      exact (h.same regs ram).advance (ip.trans skip) hi
    by_cases last : n+1 = 256
    · refine ⟨cost+7,0,?_,fun x h pc _ => (step x h pc).weaken ?_⟩
      · intro _ u le lt
        have : u = n := by omega
        subst u
        exact miss
      rintro y ⟨ip,flag,c⟩
      exact ⟨ip.trans (ite_eq_left last),flag.trans (ite_eq_left last),c.sel⟩
    obtain ⟨tail,flag,excluded,rest⟩ := ih (n := n+1) (by omega) (by omega)
    refine ⟨cost+7+tail,flag,?_,fun x h pc _ => (step x h pc).bind (m := tail) ?_⟩
    · intro good u le lt
      by_cases same : u = n
      · subst u
        exact miss
      exact excluded good u (by omega) lt
    rintro y ⟨ip,dl,c⟩
    exact rest y c (ip.trans (ite_eq_right last)) (dl.trans (ite_eq_right last))

private theorem Selected.scanNoChild (h : Selected .rmdir i rs m j x) (pc : x.pc = 0x20487c) :
    ∃ cost, ∃ flag : BitVec 8,
      (flag &&& 1 = 0 → ∀ u, 1 ≤ u → u < 256 → NoChild m j u) ∧
      PhysicalJournal.Cert cost x (fun y =>
      y.pc = 0x2048c1 ∧ y.regs[2].setWidth 8 = flag ∧ Selected .rmdir i rs m j y) := by
  obtain ⟨cost,flag,excluded,run⟩ := scanChildren i rs m j 255 (n := 1) rfl (by decide)
  refine ⟨4+cost,flag,excluded,(h.start pc).bind (m := cost) ?_⟩
  rintro y ⟨ip,dl,c⟩
  exact run y c ip dl

theorem Selected.noLinkedChild (h : Selected .rmdir i rs m j x) (pc : x.pc = 0x20487c)
    (exit : Exit rs m) :
    (∃ cost, PhysicalJournal.Cert cost x (PathReturn rs 0xffffffffffffffd9 m)) ∨
    ((∀ u : Inode, u ≠ 0 → DirTag m u → inoId m u.val ≠ 0 →
      inoNlink m u.val ≠ 0 → (inoParent m u.val).toNat ≠ j) ∧
      ∃ cost, PhysicalJournal.Cert cost x (fun y => y.pc = 0x2048d1 ∧ Selected .rmdir i rs m j y)) := by
  obtain ⟨cost,flag,excluded,scan⟩ := h.scanNoChild pc
  have checked : PhysicalJournal.Cert (cost+3) x (fun y =>
      y.pc = (if flag &&& 1 = 0 then 0x2048d1 else 0x2047ef) ∧
      y.regs[0] = 0xffffffffffffffd9 ∧ Selected .rmdir i rs m j y) := by
    refine scan.bind (m := 3) ?_
    rintro y ⟨rip,dl,s⟩
    exact s.childFlag rip dl
  by_cases empty : flag &&& 1 = 0
  · refine .inr ⟨?_,_,checked.weaken ?_⟩
    · intro u nz _
      have ne : u.val ≠ 0 := fun eq => nz (Fin.ext eq)
      exact excluded empty u.val (by omega) u.isLt
    rintro y ⟨rip,_,s⟩
    exact ⟨rip.trans (ite_eq_left empty),s⟩
  · refine .inl ⟨cost+3+4,checked.bind (m := 4) ?_⟩
    rintro y ⟨rip,ax,s⟩
    exact exit.restore (q := .rmdir) (rip.trans (ite_eq_right empty)) s.sp s.stride ax s.ram

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
