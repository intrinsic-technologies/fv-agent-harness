import Kernel.Proofs.PrepCertEntryPush

namespace Kernel.Proofs.Direct.PrepCert.Entry
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.GrubBoot
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {l : Loader} {w : InitialWorld} {e : PlatformEnv} {x y : View}

theorem base (hl : l.Valid w e x.ram) (h : Cursor l (save x) 0x20a517 y) :
    Cert w l 4 y (Cursor l (save x) 0x20a641) := by
  apply Cert.atPc h.ip
  prep_step ip20a517 with [PrepMap.lea32,leaSpec,h.si]
  prep_step ip20a51d
  prep_step ip20a51f with [PrepMap.cmpImm32,narrow]
  prep_jcc_near ip20a525 to 0x20a641 else 0x20a52b
  rw [StatusFlags.ofRFLAGS_store]
  erw [PrepMap.info_base_check (LoaderSpan.info_ok hl).1]
  refine .done ?_
  constructor <;> prep_regs [h.sp,h.bp,h.r15,h.si,h.ax,h.ram]

theorem endpoints (bank : Bank x.ram) (h : Cursor l (save x) 0x20a641 y) :
    Cert w l 4 y (fun z => Cursor l (stack l x) 0x20a655 z ∧ z.regs[1] = 1) := by
  have backing := save_backed bank
  have high : (l.info+52#64).setWidth 32 = PrepMap.spanHi ⟨l.info,52⟩ :=
    PrepMap.info_end l.info
  apply Cert.atPc h.ip
  prep_step ip20a641 with [PrepMap.lea32,leaSpec,h.si,high]
  prep_step ip20a644 with [h.bp,h.si,h.ram]
  entry_store backing
  prep_step ip20a64a with [h.bp,narrow]
  · exact PrepRam.stack_store (LoaderSpan.backed_store backing _ _) (by decide) (by decide)
  · exact PrepRam.stack_permit _ (by decide) (by decide)
  prep_step ip20a650
  refine .done ⟨⟨rfl,?_,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals prep_regs [stack,PrepMap.spanLo,high,h.sp,h.bp,h.r15,h.si,h.ax]

end Kernel.Proofs.Direct.PrepCert.Entry
