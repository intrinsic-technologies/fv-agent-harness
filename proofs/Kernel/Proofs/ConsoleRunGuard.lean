import Kernel.Proofs.NicExecGuard

namespace Kernel.Proofs.Direct.Console
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

macro "console_read " site:term:max : tactic => `(tactic|
  (refine NicExec.GuardCert.issue $site ?_ ?_ (fun _ => .nil) (fun _ => ?_)
   case refine_1 => first | rfl | (direct_normalize; done)
   all_goals try direct_normalize))

macro "console_jcc " site:term:max " to " dest:term:max " else " fall:term:max : tactic =>
  `(tactic| (refine NicExec.GuardCert.jcc $site $dest $fall (by decide +kernel) (by decide)
               (by decide) rfl ?_
             all_goals try direct_normalize))

theorem returnTo {n : Nat} {Q : View → Prop} {x : View} {pc : Addr}
    (site : Site pc Form.ret) (dest : Addr) (low : dest.toNat < 2^30)
    (ip : x.pc = pc) (g : Inside Inputs x.sp 8) (rd : memLoad x.ram x.sp 64 = dest)
    (cont : NicExec.GuardCert n ⟨dest,x.put 4 (x.sp+8),x.flags,x.ram⟩ Q) :
    NicExec.GuardCert (n+1) x Q := by
  refine .issue site ip ⟨g,rd.symm ▸ low⟩ (fun _ => .nil) (fun _ => ?_)
  change NicExec.GuardCert n ⟨memLoad x.ram x.sp 64,x.put 4 (x.sp+8),x.flags,x.ram⟩ Q
  rw [rd]
  exact cont

end Kernel.Proofs.Direct.Console
