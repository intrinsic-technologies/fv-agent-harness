import Kernel.Proofs.DwordCompareSites
import Kernel.Proofs.NicExecGuard
import Kernel.Proofs.PrepParamsBranches

namespace Kernel.Proofs.Direct.DwordCompare
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform NicExec
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem ip208ea4 : Site 0x208ea4 (Form.jcc 2 0x2a) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem nicMtu (rs : Regs) (fl : Addr) (m : Ram) (bp : rs[5] = 0x123ffd0) :
    GuardCert 2 ⟨0x208e9a,rs,fl,m⟩
      (· = ⟨if (memLoad m 0x123fec0 32).toNat < 1500 then 0x208ed0 else 0x208ea6,
        rs,(cmpSpec (memLoad m 0x123fec0 32) 1500).store fl,m⟩) := by
  have ea : rs[5] + (0xfffffef0#32).signExtend 64 = 0x123fec0 := by
    rw [bp]
    decide
  refine GuardCert.issue ip208e9a rfl ?_ (fun _ => .nil) fun _ => ?_
  · change Inside Inputs (rs[5] + (0xfffffef0#32).signExtend 64) 4
    rw [ea]
    direct_bounds
  · change GuardCert 1 ⟨0x208ea4,rs,
      (cmpSpec (memLoad m (rs[5] + (0xfffffef0#32).signExtend 64) 32) 1500).store fl,m⟩ _
    rw [ea]
    refine GuardCert.jcc ip208ea4 0x208ed0 0x208ea6 (by decide +kernel) rfl (by decide) rfl ?_
    apply GuardCert.done
    simp only [StatusFlags.ofRFLAGS_store,PrepParams.cmp_jb,decide_eq_true_eq]
    rfl

end Kernel.Proofs.Direct.DwordCompare
