import Kernel.Proofs.PrepMemoryHeader
import Kernel.Proofs.PrepCopyHigh

namespace Kernel.Proofs.Direct.PrepMemory
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

variable {w : InitialWorld} {l : Loader} {x : View}

theorem ip20adce : PrepCert.Site 0x20adce (Form.jmp8 0x35) :=
  ⟨PrepCert.Form.jmp8_ok _,PrepCert.Form.jmp8_local _,by decide +kernel,by decide,
    ⟨2,.pure,fun _ => true,rfl⟩,by prep_upper,by prep_df⟩

def recordCost : Nat := 5 + 1 + 17

theorem records_run (h : RecordInput w x) :
    PrepCert.Cert w l recordCost x (RecordOutput w x) := by
  unfold recordCost
  refine main_fields h fun bank => ?_
  have sp : (mainEnd w x).regs[4] = 0x123fef0 :=
    (put_rsp x (bump (w.payload 3).size)).trans h.sp
  have bp : (mainEnd w x).regs[5] = 0x123fff0 :=
    (put_rbp x (bump (w.payload 3).size)).trans h.bp
  prep_jmp8 ip20adce to 0x20ae05
  exact header_run h rfl sp bp rfl bank

end Kernel.Proofs.Direct.PrepMemory
