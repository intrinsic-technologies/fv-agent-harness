import Kernel.Proofs.MoveWide
import Kernel.Proofs.LogicRules
import Kernel.Proofs.ClockRead
import Kernel.Proofs.Readback

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem Cert.retTo {n : Nat} {Q : View → Prop} {x : View} {pc : Addr}
    (site : Site pc Form.ret) (dest : Addr) (low : dest.toNat < 2^30)
    (ip : x.pc = pc) (g : Inside Inputs x.sp 8) (rd : memLoad x.ram x.sp 64 = dest)
    (cont : Cert n ⟨dest,x.put 4 (x.sp+8),x.flags,x.ram⟩ Q) : Cert (n+1) x Q := by
  refine .issue site ip ⟨g,rd.symm ▸ low⟩ fun _ => ?_
  change Cert n ⟨memLoad x.ram x.sp 64,x.put 4 (x.sp+8),x.flags,x.ram⟩ Q
  rw [rd]; exact cont

theorem Cert.store64Rip {n : Nat} {Q : View → Prop} {x : View} {pc : Addr} {d : BitVec 32}
    {rex : UInt8} {r : BitVec 3} (site : Site pc (Form.store64 rex r (.rip d))) (a next : Addr)
    (hd : pc+7+d.signExtend 64 = a) (hf : pc+7 = next)
    (ip : x.pc = pc) (safe : Inside Workspace a 8)
    (cont : Cert n ⟨next,x.regs,x.flags,memStore x.ram a (x.reg (Form.operandReg rex r))⟩ Q) :
    Cert (n+1) x Q := by
  refine .issue site ip ?_ fun _ => ?_
  · change Inside Workspace (x.pc+7+d.signExtend 64) 8
    rw [ip,hd]; exact safe
  · change Cert n ⟨x.pc+7,x.regs,x.flags,
      memStore x.ram (x.pc+7+d.signExtend 64) (x.reg (Form.operandReg rex r))⟩ Q
    rw [ip,hd,hf]; exact cont

macro "direct_wide" : tactic => `(tactic|
  simp [Form.load64,Form.store64,Form.operandReg,Form.shl64,Form.or64,ClockRead.form,
    noGuard,Effect.apply,Write.ram,View.sp,View.put,View.ea,View.reg,rmReg,srcReg,
    gprNumber,modrmRm,modrmReg,rexB,rexR,AddrMode.tail,Disp.value,Disp.bytes,
    Vector.getElem_set,Form.overwrite])

macro "wide_step " site:term : tactic => `(tactic|
  (refine Cert.issue $site ?_ ?_ (fun _ => ?_)
   case refine_1 => first | rfl | (direct_wide; done)
   all_goals try direct_wide))

macro "read_step " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (wide_step $site
   all_goals try simp (disch := first | decide +kernel | omega)
     [$[$facts:term],*]))

macro "direct_return " site:term:max " to " target:term:max " with " "[" facts:term,* "]" :
    tactic => `(tactic|
  (refine Cert.retTo $site $target (by decide) rfl ?_ ?_ ?_
   all_goals try direct_normalize
   · direct_guard [$facts,*]
   · direct_readback [$facts,*]))

end Kernel.Proofs.Direct
