import Kernel.Proofs.FamilyPathsRemoveProbe

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.KernelObjects.Ramfs (inoId inoNlink inoParent)
open Kernel.Proofs.Registry.PC
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {i : Fin 16} {rs : Regs} {m : Ram} {x : View} {j n : Nat}

theorem probe (i : Fin 16) (rs : Regs) (m : Ram) (j : Nat) (hi : n < 256) :
    ∃ cost, ∃ next : Addr, (next = 0x2048c1 ∨ next = 0x204890) ∧
      ∀ x, Cursor i rs m j n x → x.pc = 0x2048b0 →
      PhysicalJournal.Cert cost x (fun y => y.pc = next ∧ y.regs = x.regs ∧ y.ram = x.ram) := by
  by_cases free : inoId m n = 0
  · refine ⟨2,0x204890,.inr rfl,fun x h pc => (h.idTest pc hi).weaken ?_⟩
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
  · refine ⟨4,0x204890,.inr rfl,fun x h pc => (first x h pc).weaken ?_⟩
    rintro y ⟨ip,regs,ram⟩
    exact ⟨ip.trans (ite_eq_left gone),regs,ram⟩
  refine ⟨4+2,if inoParent m n = BitVec.ofNat 32 j then 0x2048c1 else 0x204890,
    by split <;> simp,fun x h pc => (first x h pc).bind (m := 2) ?_⟩
  rintro y ⟨ip,regs,ram⟩
  refine ((h.same regs ram).parentTest (ip.trans (ite_eq_right gone)) hi).weaken ?_
  rintro z ⟨rip,r,s⟩
  exact ⟨rip,r.trans regs,s.trans ram⟩

theorem children (i : Fin 16) (rs : Regs) (m : Ram) (j fuel : Nat)
    (stop : n + fuel = 256) (hi : n < 256) :
    ∃ cost, ∃ flag : BitVec 8, ∀ x, Cursor i rs m j n x → x.pc = 0x2048b0 →
      x.regs[2].setWidth 8 = 1 → PhysicalJournal.Cert cost x (fun y =>
        y.pc = 0x2048c1 ∧ y.regs[2].setWidth 8 = flag ∧ Selected .rmdir i rs m j y) := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨cost,next,whereTo,run⟩ := probe i rs m j hi
    rcases whereTo with hit | skip
    · refine ⟨cost,1,fun x h pc dl => (run x h pc).weaken ?_⟩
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
    · refine ⟨cost+7,0,fun x h pc _ => (step x h pc).weaken ?_⟩
      rintro y ⟨ip,flag,c⟩
      exact ⟨ip.trans (ite_eq_left last),flag.trans (ite_eq_left last),c.sel⟩
    obtain ⟨tail,flag,rest⟩ := ih (n := n+1) (by omega) (by omega)
    refine ⟨cost+7+tail,flag,fun x h pc _ => (step x h pc).bind (m := tail) ?_⟩
    rintro y ⟨ip,dl,c⟩
    exact rest y c (ip.trans (ite_eq_right last)) (dl.trans (ite_eq_right last))

theorem Selected.scan (h : Selected .rmdir i rs m j x) (pc : x.pc = 0x20487c) :
    ∃ cost, ∃ flag : BitVec 8, PhysicalJournal.Cert cost x (fun y =>
      y.pc = 0x2048c1 ∧ y.regs[2].setWidth 8 = flag ∧ Selected .rmdir i rs m j y) := by
  obtain ⟨cost,flag,run⟩ := children i rs m j 255 (n := 1) rfl (by decide)
  refine ⟨4+cost,flag,(h.start pc).bind (m := cost) ?_⟩
  rintro y ⟨ip,dl,c⟩
  exact run y c ip dl

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
