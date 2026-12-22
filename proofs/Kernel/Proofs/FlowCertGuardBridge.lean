import Kernel.Proofs.FlowCertJournal
import Kernel.Proofs.NicExecGuard

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs
set_option autoImplicit false

variable {x : View} {n : Nat} {Q : View → Prop} {pc : Addr}

theorem GuardPath.ofGuard (h : NicExec.GuardCert n x Q) : GuardPath n x Q := by
  induction h with
  | done result => exact .done result
  | issue site ip g safe _ ih => exact .issue (.inl ⟨site,safe⟩) ip g ih

theorem guardReturn (site : Site pc Form.ret) (dest : Addr) (low : dest.toNat < 2^30)
    (ip : x.pc = pc) (g : Inside Inputs x.sp 8) (rd : memLoad x.ram x.sp 64 = dest)
    (cont : NicExec.GuardCert n ⟨dest,x.put 4 (x.sp+8),x.flags,x.ram⟩ Q) :
    NicExec.GuardCert (n+1) x Q := by
  refine .issue site ip ⟨g,rd.symm ▸ low⟩ (fun _ => .nil) fun _ => ?_
  change NicExec.GuardCert n ⟨memLoad x.ram x.sp 64,x.put 4 (x.sp+8),x.flags,x.ram⟩ Q
  rw [rd]
  exact cont

end Kernel.Proofs.Direct.FlowCert
