import Kernel.Proofs.NanoTimeCall
import Kernel.Proofs.NicExecGuard

namespace Kernel.Proofs.Direct.NanoTime
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open NicExec

namespace Guard

theorem retTo {n : Nat} {Q : View → Prop} {x : View} {pc : Addr}
    (site : Site pc Form.ret) (dest : Addr) (low : dest.toNat < 2^30)
    (ip : x.pc = pc) (g : Inside Inputs x.sp 8) (rd : memLoad x.ram x.sp 64 = dest)
    (cont : GuardCert n ⟨dest,x.put 4 (x.sp+8),x.flags,x.ram⟩ Q) : GuardCert (n+1) x Q := by
  refine .issue site ip ⟨g,rd.symm ▸ low⟩ (fun _ => .nil) fun _ => ?_
  change GuardCert n ⟨memLoad x.ram x.sp 64,x.put 4 (x.sp+8),x.flags,x.ram⟩ Q
  rw [rd]; exact cont

theorem load64Rip {n : Nat} {Q : View → Prop} {x : View} {pc : Addr} {d : BitVec 32}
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

macro "nano_reg " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine GuardCert.issue $site ?_ ?_ (fun _ => .nil) (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [$facts,*]; done)
   all_goals try direct_regs [$facts,*]))

theorem convert {p : Addr} {a b : BitVec 32} (sites : Conversion p a b)
    {x : View} (ip : x.pc = p) {tick start d : Addr}
    (ax : x.regs[0] = tick) (first : boot x.ram = start) (freq : mhz x.ram = d)
    (nz : d ≠ 0) : GuardCert 8 x (Converted p x (tick-start) d) := by
  unfold boot at first
  unfold mhz at freq
  apply GuardCert.atPc ip
  refine GuardCert.issue sites.sub rfl ?_ (fun _ => .nil) (fun _ => ?_)
  · change Inside Inputs (p+7+a.signExtend 64) 8
    rw [sites.subTarget]
    exact boot_input
  change GuardCert 7 ⟨p+7,Vector.set x.regs (gprIndex 0)
      (x.regs[0] - memLoad x.ram (p+7+a.signExtend 64) 64),
    (subSpec x.regs[0] (memLoad x.ram (p+7+a.signExtend 64) 64)).2.store x.flags,x.ram⟩ _
  rw [sites.subTarget,first,ax]
  refine load64Rip sites.load 0x20d200 (p+14) sites.loadTarget
    (BitVec.add_assoc p 7 7) rfl mhz_input ?_
  rw [freq]
  nano_reg sites.clear₁ with [Form.xor32,BitVec.add_assoc]
  nano_reg sites.div₁ with [Form.div64,Form.div64_quot,Form.div64_rem,BitVec.add_assoc]
  · exact Form.div64_zero_high _ _ nz
  nano_reg sites.mul₁ with [Form.imul64Imm32,Form.mulImm32,Form.imul64_value,BitVec.add_assoc]
  nano_reg sites.mul₂ with [Form.imul64Imm32,Form.mulImm32,Form.imul64_value,BitVec.add_assoc]
  nano_reg sites.clear₂ with [Form.xor32,BitVec.add_assoc]
  nano_reg sites.div₂ with [Form.div64,Form.div64_quot,Form.div64_rem,BitVec.add_assoc]
  · exact Form.div64_zero_high _ _ nz
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,⟨_,rfl⟩,rfl⟩
  · simp [fraction,scaledRem]
  · simp
  · simp [scaledRem]
  · simp [whole]
  · intro j hj free
    simp at free
    obtain ⟨a0,a1,a2,a6⟩ := free
    simp [Ne.symm a0,Ne.symm a1,Ne.symm a2,Ne.symm a6]

theorem readReturn {s ret : Addr} {x : View} (sp : x.regs[4] = s)
    (stack : Inside Inputs s 8) (target : ret.toNat < 2^30)
    (fetch : memLoad x.ram s 64 = ret) (tick : Addr) :
    GuardCert 3 ⟨0x2074f2,ClockRead.stamp x.regs tick,x.flags,x.ram⟩ (ReadPost s ret x tick) := by
  refine GuardCert.issue Clock.ip2074f2 rfl trivial (fun _ => .nil) (fun _ => ?_)
  direct_wide
  refine GuardCert.issue Clock.ip2074f6 rfl trivial (fun _ => .nil) (fun _ => ?_)
  direct_wide
  refine retTo Clock.ip2074f9 ret target rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg,ClockRead.stamp,sp] using stack
  · simpa [View.sp,View.reg,ClockRead.stamp,sp] using fetch
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_,⟨_,rfl⟩,rfl⟩
  · simp [View.put,View.sp,View.reg,ClockRead.stamp,sp]
  · simp [View.put,ClockRead.stamp,Clock.shift_value,shiftCount,Clock.or_value,Clock.combine]
  · intro j hj keep
    simp at keep
    obtain ⟨a,b,c⟩ := keep
    simp [View.put,ClockRead.stamp,Ne.symm a,Ne.symm b,Ne.symm c]

end Guard
end Kernel.Proofs.Direct.NanoTime
