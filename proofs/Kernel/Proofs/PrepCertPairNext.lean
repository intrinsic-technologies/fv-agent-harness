import Kernel.Proofs.PrepCertPairState
import Kernel.Proofs.PrepCertPairSites

namespace Kernel.Proofs.Direct.PrepCert.Pairs
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.GrubBoot PrepMemory PrepMap
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {m : Ram}
variable {x : View} {i j : Nat}

theorem nextInner (d : Data w l e m) (hi : i < total l) (hj : j < i)
    (h : Inner w l m i j 0x20ab23 x) :
    Cert w l 3 x (Inner w l m i (j+1) (if i = j+1 then 0x20aafb else 0x20ab2b)) := by
  have small := d.size
  have eq := beq (i := i) (j := j+1) (by omega) (by omega)
  apply Cert.atPc h.ip
  prep_step ip20ab23 with [h.r9,bump_next]
  prep_step ip20ab26 with [h.dx]
  refine Cert.jcc ip20ab29 0x20aafb 0x20ab2b (by decide +kernel) (by decide)
    (by unfold inText; decide) (by unfold inText; decide) rfl ?_
  rw [StatusFlags.ofRFLAGS_store,PrepParams.cmp_je]
  erw [eq]
  simp only [decide_eq_true_eq]
  refine .done ⟨⟨rfl,?_,?_,?_,?_,?_,h.ram⟩,?_,?_,?_⟩
  all_goals prep_regs [h.sp,h.bp,h.ax,h.cx,h.dx,h.di,h.r8,bump_next]

theorem nextOuter (d : Data w l e m) (hi : i < total l)
    (h : Outer l m i 0x20aafb x) :
    Cert w l 5 x (Outer l m (i+1) (if i+1 = total l then 0x20ab4c else 0x20ab0a)) := by
  have small := d.size
  have eq := beq (i := i+1) (j := total l) (by omega) small
  apply Cert.atPc h.ip
  prep_step ip20aafb with [h.dx,bump_next]
  prep_step ip20aafe with [h.ax]
  prep_step ip20ab01 with [Form.setByteX,PrepParams.byteWrite]
  prep_step ip20ab05 with [h.cx]
  refine Cert.jcc ip20ab08 0x20ab4c 0x20ab0a (by decide +kernel) (by decide)
    (by unfold inText; decide) (by unfold inText; decide) rfl ?_
  rw [StatusFlags.ofRFLAGS_store,PrepParams.cmp_je]
  erw [eq]
  simp only [decide_eq_true_eq]
  refine .done ⟨rfl,?_,?_,?_,?_,?_,h.ram⟩
  all_goals prep_regs [h.sp,h.bp,h.ax,h.cx,bump_next]

end Kernel.Proofs.Direct.PrepCert.Pairs
