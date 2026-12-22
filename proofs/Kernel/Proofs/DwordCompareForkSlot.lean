import Kernel.Proofs.DwordCompareSlot
import Kernel.Proofs.PrepParamsBranches
import Kernel.Proofs.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem ip20140e : Site 0x20140e (Form.jcc32 7 0x1c7) :=
  ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem forkPid (rs : Regs) (fl : Addr) (m : Ram) :
    Cert 2 ⟨0x201404,rs,fl,m⟩
      (· = ⟨if 0x7ffffffe < (memLoad m 0x20d1f4 32).toNat then 0x2015db else 0x201414,
         rs,(cmpSpec (memLoad m 0x20d1f4 32) 0x7ffffffe).store fl,m⟩) := by
  refine Cert.issue ip201404 rfl ?_ fun _ => ?_
  · change Inside Inputs 0x20d1f4 4
    direct_bounds
  · change Cert 1 ⟨0x20140e,rs,(cmpSpec (memLoad m 0x20d1f4 32) 0x7ffffffe).store fl,m⟩ _
    refine Cert.jcc32 ip20140e 0x2015db 0x201414 (by decide +kernel) rfl (by decide) rfl ?_
    apply Cert.done
    simp only [StatusFlags.ofRFLAGS_store,PrepParams.cmp_ja,decide_eq_true_eq]
    rfl

end Kernel.Proofs.Direct.SlotModel.DwordCompare
