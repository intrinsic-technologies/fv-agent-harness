import Kernel.Proofs.FamilyPathsMkdirNameLoop

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inodeAddr_bounds)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {m n : Ram} {i j : Nat} {x : View}

inductive NameRun (i : Nat) : Nat → Ram → Ram → Prop
  | limit {m : Ram} : NameRun i 60 m (nameUpdate m i 60 0)
  | nul {m : Ram} {j : Nat} : j < 60 → nameByte m j = 0 → NameRun i j m (nameUpdate m i j 0)
  | write {m n : Ram} {j : Nat} : j < 60 → nameByte m j ≠ 0 →
      NameRun i (j+1) (nameUpdate m i j (nameByte m j)) n → NameRun i j m n

theorem NameRun.frame (run : NameRun i j m n) (hi : i < 256) :
    Frame (nameOutside i) m n := by
  induction run with
  | limit => exact nameFrame _ 0 hi (j := 60) (by decide)
  | nul hj _ => exact nameFrame _ 0 hi (Nat.le_of_lt hj)
  | write hj _ _ ih => exact (nameFrame _ _ hi (Nat.le_of_lt hj)).trans ih

theorem mkdirNameRun (m : Ram) (hi : i < 256) (fuel : Nat) (stop : j + fuel = 60)
    (hj : j < 60) :
    ∃ cost n, NameRun i j m n ∧
      ∀ x, MkdirWriting m i x → x.pc = 0x204750 → x.regs[0] = bump j →
        Registry.PC.PhysicalJournal.Cert cost x (MkdirNamed n i) := by
  induction fuel generalizing j m with
  | zero => omega
  | succ remaining ih =>
    by_cases nul : nameByte m j = 0
    · refine ⟨3+3,_,NameRun.nul hj nul,
        fun x h pc ax => (h.probeName pc ax hj).bind ?_⟩
      rintro y ⟨ip,atJ,_,r⟩
      exact r.endName (ip.trans (ite_eq_left nul)) atJ hi (Nat.le_of_lt hj)
    have advance : ∀ x, MkdirWriting m i x → x.pc = 0x204750 → x.regs[0] = bump j →
        Registry.PC.PhysicalJournal.Cert (3+4) x (fun y =>
          y.pc = (if j+1 = 60 then 0x204768 else 0x204750) ∧ y.regs[0] = bump (j+1) ∧
          MkdirWriting (nameUpdate m i j (nameByte m j)) i y) := by
      intro x h pc ax
      refine (h.probeName pc ax hj).bind ?_
      rintro y ⟨ip,atJ,cl,r⟩
      exact r.storeName (ip.trans (ite_eq_right nul)) atJ cl hi hj
    by_cases last : j+1 = 60
    · refine ⟨7+(1+3),nameUpdate (nameUpdate m i j (nameByte m j)) i 60 0,NameRun.write hj nul (by rw [last]; exact NameRun.limit),
        fun x h pc ax => (advance x h pc ax).bind ?_⟩
      rintro y ⟨ip,_,r⟩
      refine (r.limitName (ip.trans (ite_eq_left last))).bind ?_
      rintro z ⟨endPc,atLimit,t⟩
      exact t.endName endPc atLimit hi (by decide)
    obtain ⟨cost,n,frame,run⟩ :=
      ih (j := j+1) (nameUpdate m i j (nameByte m j)) (by omega) (by omega)
    refine ⟨7+cost,n,NameRun.write hj nul frame,fun x h pc ax => (advance x h pc ax).bind ?_⟩
    rintro y ⟨ip,atNext,r⟩
    exact run y r (ip.trans (ite_eq_right last)) atNext

theorem MkdirCleared.namedRun (h : MkdirCleared m i x) (hi : i < 256) :
    ∃ cost n, NameRun i 0 (mkdirHeader x.ram i) n ∧
      Registry.PC.PhysicalJournal.Cert (6+(7+cost)) x (MkdirNamed n i) := by
  obtain ⟨cost,n,frame,run⟩ := mkdirNameRun (mkdirHeader x.ram i) hi 60 (j := 0) rfl (by decide)
  refine ⟨cost,n,frame,(h.identify hi).bind ?_⟩
  rintro y ⟨pc,r⟩
  refine (r.header pc hi).bind ?_
  rintro z ⟨ip,ax,t⟩
  exact run z t ip ax

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths
