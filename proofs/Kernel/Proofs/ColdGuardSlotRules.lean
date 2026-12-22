import Kernel.Proofs.NicExecGuard

namespace Kernel.Proofs.Direct.NicExec
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false

theorem GuardCert.iterate {cost limit : Nat} (I : Nat → View → Prop)
    (body : ∀ {i x}, i < limit → I i x → GuardCert cost x (I (i+1)))
    {i x} (left : Nat) (count : i + left = limit) (h : I i x) :
    GuardCert (cost * left) x (I limit) := by
  induction left generalizing i x with
  | zero =>
    have eq : i = limit := by omega
    exact .done (eq ▸ h)
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    exact (body (by omega) h).bind fun _ next => ih (by omega) next

theorem GuardCert.load64Rip {n : Nat} {Q : View → Prop} {x : View} {pc : Addr} {d : BitVec 32}
    {rex : UInt8} {r : BitVec 3} (site : Site pc (Form.load64 rex r (.rip d))) (a next : Addr)
    (hd : pc+7+d.signExtend 64 = a) (hf : pc+7 = next)
    (ip : x.pc = pc) (safe : Inside Inputs a 8)
    (cont : GuardCert n ⟨next,x.put (Form.operandReg rex r) (memLoad x.ram a 64),x.flags,x.ram⟩ Q) :
    GuardCert (n+1) x Q := by
  refine .issue site ip ?_ (fun _ => .nil) fun _ => ?_
  · change Inside Inputs (x.pc+7+d.signExtend 64) 8
    rw [ip,hd]; exact safe
  · change GuardCert n ⟨x.pc+7,x.put (Form.operandReg rex r)
        (memLoad x.ram (x.pc+7+d.signExtend 64) 64),x.flags,x.ram⟩ Q
    rw [ip,hd,hf]; exact cont

theorem GuardCert.retTo {n : Nat} {Q : View → Prop} {x : View} {pc : Addr}
    (site : Site pc Form.ret) (dest : Addr) (low : dest.toNat < 2^30)
    (ip : x.pc = pc) (g : Inside Inputs x.sp 8) (rd : memLoad x.ram x.sp 64 = dest)
    (cont : GuardCert n ⟨dest,x.put 4 (x.sp+8),x.flags,x.ram⟩ Q) : GuardCert (n+1) x Q := by
  refine .issue site ip ⟨g,rd.symm ▸ low⟩ (fun _ => .nil) fun _ => ?_
  change GuardCert n ⟨memLoad x.ram x.sp 64,x.put 4 (x.sp+8),x.flags,x.ram⟩ Q
  rw [rd]; exact cont

end Kernel.Proofs.Direct.NicExec
