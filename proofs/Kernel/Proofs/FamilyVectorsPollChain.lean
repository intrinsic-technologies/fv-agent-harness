import Kernel.Proofs.HighCertShadow

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n : Nat}
  {b : PlatformState} {J : Addr → UInt8 → Prop} {Q : View → Prop}

theorem shadow_mask {z y : View} (sh : Direct.HighCert.Shadow w z y) :
    Direct.HighCert.mask w y = z := by
  have m := Direct.HighCert.Shadow.masked w y
  have ram : (Direct.HighCert.mask w y).ram = z.ram := by
    apply Std.ExtHashMap.ext_getElem?
    intro p
    change peek _ p = peek _ p
    by_cases key : w.inPayload 3 p
    · exact (m.absent p key).trans (sh.absent p key).symm
    · exact (m.mem p key).symm.trans (sh.mem p key)
  have hpc : (Direct.HighCert.mask w y).pc = z.pc := sh.pc
  have hregs : (Direct.HighCert.mask w y).regs = z.regs := sh.regs
  have hfl : (Direct.HighCert.mask w y).flags = z.flags := sh.flags
  rcases z with ⟨zpc,zregs,zflags,zram⟩
  change (⟨(Direct.HighCert.mask w y).pc,(Direct.HighCert.mask w y).regs,
    (Direct.HighCert.mask w y).flags,(Direct.HighCert.mask w y).ram⟩ : View) = ⟨zpc,zregs,zflags,zram⟩
  rw [hpc,hregs,hfl,ram]

end Kernel.Proofs.Direct.SlotModel.SysTransition
