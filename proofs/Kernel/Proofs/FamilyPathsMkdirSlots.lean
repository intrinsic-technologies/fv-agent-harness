import Kernel.Proofs.FamilyPathsMkdirScan

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs (inoId)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {m : Ram} {i : Nat} {x : View}

def MkdirSlots (m : Ram) (i : Nat) : Prop :=
  (∃ cost j, i ≤ j ∧ j < 256 ∧ inoId m j = 0 ∧
    ∀ x, MkdirScan m i x → x.pc = 0x2046e0 →
      Registry.PC.Journal.Cert cost x (fun y => y.pc = 0x2046f7 ∧ MkdirTested m j y)) ∨
  (∃ cost, ∀ x, MkdirScan m i x → x.pc = 0x2046e0 →
      Registry.PC.Journal.Cert cost x (fun y => y.pc = 0x204796 ∧ y.regs[4] = 0x123fec0 ∧ y.ram = m))

theorem MkdirScan.skip (h : MkdirScan m i x) (pc : x.pc = 0x2046e0)
    (hi : i < 256) (used : inoId m i ≠ 0) :
    Registry.PC.Journal.Cert (4+6) x (fun y =>
      y.pc = (if i+1 = 256 then 0x204796 else 0x2046e0) ∧ MkdirScan m (i+1) y) := by
  refine (h.probe pc hi).bind ?_
  rintro y ⟨ip,test⟩
  exact test.occupied (ip.trans (ite_eq_right used)) hi used

theorem mkdirSlots (m : Ram) (fuel : Nat) (stop : i + fuel = 256) (hi : i < 256) :
    MkdirSlots m i := by
  induction fuel generalizing i with
  | zero => omega
  | succ n ih =>
    by_cases free : inoId m i = 0
    · refine .inl ⟨4,i,Nat.le_refl i,hi,free,fun x h pc => (h.probe pc hi).weaken ?_⟩
      rintro y ⟨ip,test⟩
      exact ⟨ip.trans (ite_eq_left free),test⟩
    by_cases last : i+1 = 256
    · refine .inr ⟨10,fun x h pc => (h.skip pc hi free).weaken ?_⟩
      rintro y ⟨ip,next⟩
      exact ⟨ip.trans (ite_eq_left last),next.sp,next.ram⟩
    rcases ih (i := i+1) (by omega) (by omega) with
      ⟨cost,j,lo,bound,vacant,run⟩ | ⟨cost,run⟩
    · refine .inl ⟨10+cost,j,by omega,bound,vacant,fun x h pc => (h.skip pc hi free).bind ?_⟩
      rintro y ⟨ip,next⟩
      exact run y next (ip.trans (ite_eq_right last))
    · refine .inr ⟨10+cost,fun x h pc => (h.skip pc hi free).bind ?_⟩
      rintro y ⟨ip,next⟩
      exact run y next (ip.trans (ite_eq_right last))

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths
