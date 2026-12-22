import Kernel.Proofs.EntryRestoreRepPrep
import Kernel.Proofs.PrepNmiEffects

namespace Kernel.Proofs.Direct.EntryRestore.Rep.Prep
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.GrubBoot
open Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Statement
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

def BootFill.early : BootFill → Bool
  | .stack => false
  | _ => true

variable {j : BootFill} {i : Nat} {s u : GrubBoot.State}

theorem BootFill.offScratch (j : BootFill) (p : Addr) (hp : j.area p) :
    ¬ PrepNmi.Scratch j.early p := by
  cases j <;> simp only [area,Window,base,count,op,Op.width,Op.bits,PrepNmi.Scratch,
    early,PrepNmi.top,Bool.false_eq_true,↓reduceIte] at * <;> omega

theorem Cursor.resumedFilled (h : Cursor j i s) (r : PrepNmi.RestoredRep j.early s u)
    (filled : j.filled i s.cpu.external) : j.filled i u.cpu.external := by
  have bound : j.op.width*i ≤ j.op.width*j.count := Nat.mul_le_mul_left _ (Nat.le_of_lt h.left)
  have lim := j.range.2.1
  unfold BootFill.loc at lim
  apply Bytes.frame filled r.frame (by omega)
  intro p hp
  apply j.offScratch
  exact ⟨hp.1,Nat.lt_of_lt_of_le hp.2 (Nat.add_le_add_left bound _)⟩

theorem Cursor.resume (h : Cursor j i s) (r : PrepNmi.RestoredRep j.early s u) :
    Cursor j i u := by
  refine ⟨h.left,r.ip.trans h.ip,?_,?_,?_,?_,?_,?_⟩
  · rw [regRdi,r.gpr]
    exact h.dst
  · rw [regRcx,r.gpr]
    exact h.remaining
  · rw [value,regRax,r.gpr]
    exact h.val
  · obtain ⟨a,b,cpu⟩ := r.exactCpu
    rw [cpu]
    rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> exact h.es
  · have eq := congrArg (fun x => BitVec.extractLsb' 10 1 x) r.flags
    exact (extract_clear u.cpu.RFLAGS 10 (by decide) (by decide)).symm.trans
      (eq.trans ((extract_clear s.cpu.RFLAGS 10 (by decide) (by decide)).trans h.df))
  · intro p hp
    rw [r.frame _ (j.offScratch p hp)]
    exact h.mem p hp

end Kernel.Proofs.Direct.EntryRestore.Rep.Prep
