import Kernel.Proofs.PrepCert
import Kernel.Proofs.PrepQuietZeroPost
import Kernel.Proofs.PrepQuietZeroSites
import Kernel.Proofs.PrepRamGuards
import Kernel.Proofs.PrepQuietExit

namespace Kernel.Proofs.Direct.PrepQuiet.Page
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 800000

variable {w : InitialWorld} {l : Loader} {x y : View}

theorem call (pc : x.pc = 0x20ac31) (sp : x.regs[4] = 0x123fef0)
    (arg : x.regs[7] = 0x803000) (bank : Bank x.ram) :
    PrepCert.Cert w l 1 x (Called x) := by
  have addr : x.sp-8 = 0x123fee8 := by
    change x.regs[4]-8 = _
    rw [sp] <;> rfl
  have store : PrepCert.Store x.ram (x.sp-8) 8 := by
    rw [addr]
    exact PrepRam.stack_store bank (by decide) (by decide)
  have ok : PrepCert.Permit w l (.store (x.sp-8) 0x20ac36#64) := by
    rw [addr]
    exact PrepRam.stack_permit _ (by decide) (by decide)
  refine PrepCert.Cert.call ip20ac31 0x206f40 0x20ac36 (by decide +kernel)
    (by decide) (by unfold inText; decide) pc store ok (.done ⟨rfl,?_,?_,?_,?_⟩)
  · change (Vector.set x.regs 4 (x.sp-8))[4] = _
    simp; exact addr
  · change (Vector.set x.regs 4 (x.sp-8))[7] = _
    simp [arg]
  · intro j hj keep
    have ne : 4 ≠ j := fun eq => keep (by simp [eq])
    change (Vector.set x.regs 4 (x.sp-8))[j] = _
    simp [ne]
  · change memStore x.ram (x.sp-8) 0x20ac36#64 = _
    rw [addr]

theorem Called.bank (h : Called x y) (bank : Bank x.ram) : Bank y.ram := by
  rw [h.ram]
  exact LoaderSpan.backed_store bank _ _

theorem entry (c : Called x y) (bank : Bank y.ram) :
    PrepCert.Cert w l 10 y (ZeroPage.Entered y 0x803000) := by
  have addr : y.sp-8 = 0x123fee0 := by
    change y.regs[4]-8 = _
    rw [c.sp] <;> rfl
  have save : PrepCert.Store y.ram (y.sp-8) 8 := by
    rw [addr]
    exact PrepRam.stack_store bank (by decide) (by decide)
  have ok : PrepCert.Permit w l (.store (y.sp-8) y.regs[5]) := by
    rw [addr]
    exact PrepRam.stack_permit _ (by decide) (by decide)
  apply PrepCert.Cert.atPc c.pc
  refine .issue ip206f40 rfl save fun _ => ⟨?_,ok,?_⟩
  · change inText 0x206f41
    unfold inText
    decide
  direct_regs [PrepCert.Form.push,shortReg]
  prep_step ip206f41 with [c.arg]
  prep_step ip206f44 with [c.arg]
  prep_step ip206f47 with [c.arg]
  prep_step ip206f4b with [c.arg]
  prep_step ip206f55 with [c.arg]
  prep_step ip206f58 with [c.arg]
  prep_step ip206f5b with [c.arg]
  prep_step ip206f5f with [c.arg]
  prep_step ip206f61 with [c.arg]
  apply PrepCert.Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,rfl⟩
  · simp <;> rfl
  · simp
  · simp
  · simp
  · intro j hj free
    simp at free
    obtain ⟨a,b,d,e⟩ := free
    simp [Ne.symm a,Ne.symm b,Ne.symm d,Ne.symm e]
  · exact ⟨_,rfl⟩

end Kernel.Proofs.Direct.PrepQuiet.Page
