import Kernel.Proofs.UserCopyRunBulk
import Kernel.Proofs.UserCopyRunSlotSites
import Kernel.Proofs.UserCopyRunAccess

namespace Kernel.Proofs.Direct.UserCopy.Bulk
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4200000

def resumePC (wr : Bool) : Addr := if wr then 0x205bea else 0x2059c7

structure Called (wr : Bool) (i : Fin 16) (s : Addr) (x y : View) : Prop where
  pc : y.pc = 0x207d00
  sp : y.regs[4] = s-8
  index : y.regs[7] = bump i.val
  va : y.regs[6] = user wr x
  upper : y.regs[2] = user wr x + x.regs[1]
  mode : y.regs[1] = if wr then 1 else 0
  mem : y.ram = memStore (fault s x) (s-8) (resumePC wr)
  bp : y.regs[5] = s+64
  proc : y.regs[12] = x.regs[7]
  bx : y.regs[3] = x.regs[1]
  src : y.regs[14] = x.regs[2]
  dst : y.regs[15] = x.regs[6]

variable {s : Addr} {wr : Bool} {i : Fin 16} {x y z : View}

theorem checkCall (a : Added wr s x y) (proc : x.regs[7] = Transport.proc .pinned i)
    (fit : (user wr x).toNat + x.regs[1].toNat < 2^64)
    (stack : Inside Workspace (s-8) 8) : Cert 10 y (Called wr i s x) := by
  have pc := a.pc.trans (ite_eq_right (Nat.not_le.mpr fit))
  have slot : ((bump i.val).setWidth 32).setWidth 64 = bump i.val := by
    apply BitVec.eq_of_toNat_eq
    simp only [bump,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    omega
  apply Cert.atPc pc
  cases wr
  case' false =>
    copy_from_check [a.proc,proc,UserMap.sub64,Form.sub_value,UserMap.imul32Imm32,
      Form.mul_value,UserMap.proc_slot32,slot,a.sp]
  case' true =>
    copy_to_check [a.proc,proc,UserMap.sub64,Form.sub_value,UserMap.imul32Imm32,
      Form.mul_value,UserMap.proc_slot32,slot,a.sp]
  all_goals
    apply Cert.done
    refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals simp [a.sp,a.bp,a.src,a.dst,a.bx,a.upper,a.mem,Form.xor_self,
      resumePC,user,proc,bump]

theorem Called.fetch (c : Called wr i s x y) :
    memLoad y.ram (s-8) 64 = resumePC wr := by rw [c.mem,word64_at]

structure Checked (wr : Bool) (s result : Addr) (x y z : View) : Prop extends
    CoreRegs s x z where
  pc : z.pc = if result = 0 then setupPC wr else exitPC wr
  mem : z.ram = y.ram

theorem test_ne (af : Bool) (a : Addr) :
    condHolds 5#4 (testSpec af a a) = !(a == 0) := by
  exact congrArg Bool.not (Form.test_equal af a)

theorem checkResult {v : Addr} (c : Called wr i s x y)
    (r : Access.Post (s-16) (resumePC wr) v y z) :
    Cert 3 z (Checked wr s v x z) := by
  have sp : z.regs[4] = s := by rw [r.sp,BitVec.sub_add_cancel]
  have bp := (r.regs 5 (by decide) (by decide)).trans c.bp
  have proc := (r.regs 12 (by decide) (by decide)).trans c.proc
  have bx := (r.regs 3 (by decide) (by decide)).trans c.bx
  have src := (r.regs 14 (by decide) (by decide)).trans c.src
  have dst := (r.regs 15 (by decide) (by decide)).trans c.dst
  apply Cert.atPc r.pc
  cases wr
  case' false => copy_from_result [r.value]
  case' true => copy_to_result [r.value]
  all_goals
    apply Cert.done
    refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,rfl⟩
    all_goals simp [sp,bp,proc,bx,src,dst,test_ne,exitPC,setupPC]

end Kernel.Proofs.Direct.UserCopy.Bulk
