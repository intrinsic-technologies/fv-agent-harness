import Kernel.Proofs.FlowCertTransportEarlyHighSites
import Kernel.Proofs.NicBarEarlyRamfs

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

open Kernel.Proofs.Direct.UserCopy.Bulk
open Kernel.Proofs.Direct.UserCopy.Boot.Bulk (Indexed)
variable {s : Addr} {x y : View}

theorem Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.Boot.Bulk.add (stack : Inside Workspace s 80) (e : UserCopy.Bulk.Entry true s x y) (ne : x.regs[1] ≠ 0)
    (lo : 0x1220010 ≤ s.toNat) : DirGuard 4 y (Added true s x) := by
  have area : Inside Workspace (s+16) 8 := stack.sub 16 8 (by decide)
  have pc := e.pc.trans (ite_eq_right ne)
  have dest : y.regs[5]+0xffffffffffffffd0#64 = s+16 := by rw [e.bp]; simp [BitVec.add_assoc]
  have bound := stack.1
  have nat : (s+16).toNat = s.toNat+16 := addr_sum s 16 (by omega)
  apply Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicExec.GuardCert.atPc pc
  refine DirGuard.issue
    Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.Bulk.ip205baf
    rfl ?_ (fun _ => .nil) (fun _ => ?_)
  all_goals try direct_normalize
  refine DirGuard.issue
    Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.Bulk.ip205bb2
    rfl ?_ (fun _ => ?_) (fun _ => ?_)
  · direct_normalize
    direct_guard [dest]
  · direct_normalize
    rw [dest]
    apply Journal.store <;> (first | unfold Separate | unfold BudgetSep) <;>
      (try simp only [BitVec.reduceToNat]) <;> omega
  direct_normalize
  refine DirGuard.issue
    Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.Bulk.ip205bba
    rfl ?_ (fun _ => .nil) (fun _ => ?_)
  all_goals try direct_regs [dest,e.dst,e.bx]
  refine Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicExec.GuardCert.jcc32
    Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.Bulk.ip205bbd
    0x205c8f 0x205bc3 (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply DirGuard.done
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  all_goals simp [e.sp,e.bp,e.proc,e.bx,e.src,e.dst,carry,user,exitPC,checkPC,e.mem,fault]

theorem Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.Boot.Bulk.storeSlot (stack : Inside Workspace s 80) (pc : y.pc = setupPC true)
    (c : CoreRegs s x y) (lo : 0x1220010 ≤ s.toNat) :
    DirGuard 5 y (Indexed s x y) := by
  have a : Inside Workspace (s+12) 4 := stack.sub 12 4 (by decide)
  have ix : y.regs[5]+0xffffffffffffffcc#64 = s+12 := by rw [c.bp]; simp [BitVec.add_assoc]
  have bound := stack.1
  have ixNat : (s+12).toNat = s.toNat+12 := addr_sum s 12 (by omega)
  apply Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicExec.GuardCert.atPc pc
  refine DirGuard.issue
    Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.ip205bf6
    rfl ?_ (fun _ => .nil) (fun _ => ?_)
  all_goals try direct_normalize
  refine DirGuard.issue
    Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.ip205bfb
    rfl ?_ (fun _ => .nil) (fun _ => ?_)
  all_goals try direct_regs [c.proc,UserMap.sub64,Form.sub_value]
  refine DirGuard.issue
    Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.ip205bfe
    rfl ?_ (fun _ => .nil) (fun _ => ?_)
  all_goals try direct_regs [c.proc]
  refine DirGuard.issue
    Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.ip205c02
    rfl ?_ (fun _ => .nil) (fun _ => ?_)
  all_goals try direct_regs [UserMap.imul32Imm32,Form.mul_value]
  refine DirGuard.issue
    Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.ip205c08
    rfl ?_ (fun _ => ?_) (fun _ => ?_)
  · direct_normalize
    rw [ix]; exact a
  · direct_normalize
    rw [ix]
    apply Journal.store <;> (first | unfold Separate | unfold BudgetSep) <;>
      (try simp only [BitVec.reduceToNat]) <;> omega
  direct_normalize
  apply DirGuard.done
  refine ⟨⟨?_,?_,?_,?_,?_⟩,rfl,?_⟩
  all_goals simp [c.sp,c.bp,c.bx,c.src,c.dst,KernelObjects.Proc.slotOf,BitVec.add_assoc]

theorem Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.Boot.Bulk.clearWord {z : View} (stack : Inside Workspace s 80) (c : Indexed s x y z)
    (lo : 0x1220010 ≤ s.toNat) : DirGuard 3 z (Setup true s x y) := by
  have b : Inside Workspace (s+16) 8 := stack.sub 16 8 (by decide)
  have rc : z.regs[5]+0xffffffffffffffd0#64 = s+16 := by rw [c.bp]; simp [BitVec.add_assoc]
  have bound := stack.1
  have rcNat : (s+16).toNat = s.toNat+16 := addr_sum s 16 (by omega)
  apply Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicExec.GuardCert.atPc c.pc
  refine DirGuard.issue
    Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.ip205c0b
    rfl ?_ (fun _ => .nil) (fun _ => ?_)
  all_goals try direct_normalize
  refine DirGuard.issue
    Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.ip205c0d
    rfl ?_ (fun _ => ?_) (fun _ => ?_)
  · direct_wide
    rw [rc]; exact b
  · direct_wide
    rw [rc]
    apply Journal.store <;> (first | unfold Separate | unfold BudgetSep) <;>
      (try simp only [BitVec.reduceToNat]) <;> omega
  direct_wide
  refine Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.Boot.Rules.jump
    Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.UserCopy.ip205c11 0x205c25 (by decide +kernel) (by decide) rfl ?_
  apply DirGuard.done
  refine ⟨⟨?_,?_,?_,?_,?_⟩,rfl,?_⟩
  all_goals simp [c.sp,c.bp,c.bx,c.srcReg,c.dstReg,init,c.mem,Form.xor_self,BitVec.add_assoc]

end Kernel.Proofs.Direct.NetRun.Early
