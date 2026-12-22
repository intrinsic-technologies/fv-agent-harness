import Kernel.Proofs.FamilyPathsMkdirHeader
import Kernel.Proofs.FamilyPathsMkdirName

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inodeAddr_bounds)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {m : Ram} {i j : Nat} {x : View}

def nameOutside (i : Nat) (p : Addr) : Prop :=
  ¬ Window ((inodeAddr i).toNat + 40) 61 p

theorem nameFrame (m : Ram) (v : BitVec 8) (hi : i < 256) (hj : j ≤ 60) :
    Frame (nameOutside i) m (nameUpdate m i j v) := by
  have addr := Resolve.field_toNat hi (k := j) (by omega)
  have lim := inodeAddr_bounds hi
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
  intro p hp l u
  exact hp ⟨by omega,by omega⟩

def MkdirNamed (n : Ram) (i : Nat) (y : View) : Prop :=
  y.pc = 0x20477a ∧ y.regs[0] = bump i ∧ y.regs[4] = 0x123fec0 ∧ y.regs[15] = 0 ∧ y.ram = n

theorem mkdirNameLoop (m : Ram) (hi : i < 256) (fuel : Nat) (stop : j + fuel = 60)
    (hj : j < 60) :
    ∃ cost n, Frame (nameOutside i) m n ∧
      ∀ x, MkdirWriting m i x → x.pc = 0x204750 → x.regs[0] = bump j →
        Registry.PC.PhysicalJournal.Cert cost x (MkdirNamed n i) := by
  induction fuel generalizing j m with
  | zero => omega
  | succ remaining ih =>
    by_cases nul : nameByte m j = 0
    · refine ⟨3+3,_,nameFrame m 0 hi (Nat.le_of_lt hj),
        fun x h pc ax => (h.probeName pc ax hj).bind ?_⟩
      rintro y ⟨ip,atJ,_,r⟩
      exact r.endName (ip.trans (ite_eq_left nul)) atJ hi (Nat.le_of_lt hj)
    have written := nameFrame m (nameByte m j) hi (Nat.le_of_lt hj)
    have advance : ∀ x, MkdirWriting m i x → x.pc = 0x204750 → x.regs[0] = bump j →
        Registry.PC.PhysicalJournal.Cert (3+4) x (fun y =>
          y.pc = (if j+1 = 60 then 0x204768 else 0x204750) ∧ y.regs[0] = bump (j+1) ∧
          MkdirWriting (nameUpdate m i j (nameByte m j)) i y) := by
      intro x h pc ax
      refine (h.probeName pc ax hj).bind ?_
      rintro y ⟨ip,atJ,cl,r⟩
      exact r.storeName (ip.trans (ite_eq_right nul)) atJ cl hi hj
    by_cases last : j+1 = 60
    · refine ⟨7+(1+3),_,written.trans (nameFrame _ 0 hi (j := 60) (by decide)),
        fun x h pc ax => (advance x h pc ax).bind ?_⟩
      rintro y ⟨ip,_,r⟩
      refine (r.limitName (ip.trans (ite_eq_left last))).bind ?_
      rintro z ⟨endPc,atLimit,t⟩
      exact t.endName endPc atLimit hi (by decide)
    obtain ⟨cost,n,frame,run⟩ :=
      ih (j := j+1) (nameUpdate m i j (nameByte m j)) (by omega) (by omega)
    refine ⟨7+cost,n,written.trans frame,fun x h pc ax => (advance x h pc ax).bind ?_⟩
    rintro y ⟨ip,atNext,r⟩
    exact run y r (ip.trans (ite_eq_right last)) atNext

def mkdirHeader (m : Ram) (i : Nat) : Ram := headerRam (identifiedRam m i) i

theorem MkdirCleared.named (h : MkdirCleared m i x) (hi : i < 256) :
    ∃ cost n, Frame (nameOutside i) (mkdirHeader x.ram i) n ∧
      Registry.PC.PhysicalJournal.Cert (6+(7+cost)) x (MkdirNamed n i) := by
  obtain ⟨cost,n,frame,run⟩ := mkdirNameLoop (mkdirHeader x.ram i) hi 60 (j := 0) rfl (by decide)
  refine ⟨cost,n,frame,(h.identify hi).bind ?_⟩
  rintro y ⟨pc,r⟩
  refine (r.header pc hi).bind ?_
  rintro z ⟨ip,ax,t⟩
  exact run z t ip ax

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths
