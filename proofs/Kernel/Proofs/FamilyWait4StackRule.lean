import Kernel.Proofs.FamilyWait4Sites
import Kernel.Proofs.SlotStackCert

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open Kernel.Proofs.Direct.SlotModel.StackCopy (Tame InStack)
set_option autoImplicit false
set_option maxRecDepth 8192

theorem Cert.wait4Stack {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form}
    (site : Site pc op) (ip : x.pc = pc) (g : op.guard x) (_tame : Tame pc op)
    (_stack : ∀ sample, InStack (op.eval x sample).write.journal)
    (cont : ∀ sample, Cert n ((op.eval x sample).apply x) Q) : Cert (n+1) x Q :=
  .issue site ip g cont

theorem Cert.wait4Call {n : Nat} {Q : View → Prop} {x : View} {pc : Addr} {d : BitVec 32}
    (site : Site pc (Form.call d)) (dest ret : Addr)
    (hd : pc+5+d.signExtend 64 = dest) (hf : pc+5 = ret) (low : dest.toNat < 2^30)
    (ip : x.pc = pc) (safe : Inside Workspace (x.sp-8) 8)
    (_lo : 0x1220000 ≤ (x.sp-8).toNat) (_hi : (x.sp-8).toNat + 8 ≤ 0x1240000)
    (cont : Cert n ⟨dest,x.put 4 (x.sp-8),x.flags,memStore x.ram (x.sp-8) ret⟩ Q) :
    Cert (n+1) x Q :=
  Cert.call site dest ret hd hf low ip safe cont

end Kernel.Proofs.Direct
