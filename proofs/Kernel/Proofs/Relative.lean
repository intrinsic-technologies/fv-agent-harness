import Kernel.Proofs.Symbolic

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem Cert.jcc {n : Nat} {Q : View → Prop} {x : View} {pc : Addr} {c : BitVec 4} {d : BitVec 8}
    (site : Site pc (Form.jcc c d)) (to fall : Addr)
    (hd : pc+2+d.signExtend 64 = to) (hf : pc+2 = fall) (low : to.toNat < 2^30)
    (ip : x.pc = pc)
    (cont : Cert n {x with pc := if condHolds c (StatusFlags.ofRFLAGS x.flags) then to else fall} Q) :
    Cert (n+1) x Q := by
  refine .issue site ip ?_ fun _ => ?_
  · change _ → (x.pc + 2 + d.signExtend 64).toNat < 2^30
    rw [ip,hd]; exact fun _ => low
  · change Cert n {x with pc := if condHolds c (StatusFlags.ofRFLAGS x.flags) then
        x.pc + 2 + d.signExtend 64 else x.pc+2} Q
    rw [ip,hd,hf]; exact cont

theorem Cert.call {n : Nat} {Q : View → Prop} {x : View} {pc : Addr} {d : BitVec 32}
    (site : Site pc (Form.call d)) (to ret : Addr)
    (hd : pc+5+d.signExtend 64 = to) (hf : pc+5 = ret) (low : to.toNat < 2^30)
    (ip : x.pc = pc) (safe : Inside Workspace (x.sp-8) 8)
    (cont : Cert n ⟨to,x.put 4 (x.sp-8),x.flags,memStore x.ram (x.sp-8) ret⟩ Q) :
    Cert (n+1) x Q := by
  refine .issue site ip ⟨safe,?_⟩ fun _ => ?_
  · rw [ip,hd]; exact low
  · change Cert n ⟨x.pc+5+d.signExtend 64,x.put 4 (x.sp-8),x.flags,
      memStore x.ram (x.sp-8) (x.pc+5)⟩ Q
    rw [ip,hd,hf]; exact cont

theorem Cert.storeRip {n : Nat} {Q : View → Prop} {x : View} {pc : Addr} {d v : BitVec 32}
    {rex : UInt8} (site : Site pc (Form.storeImm rex (.rip d) v)) (a next value : Addr)
    (hd : pc+11+d.signExtend 64 = a) (hf : pc+11 = next) (hv : v.signExtend 64 = value)
    (ip : x.pc = pc) (safe : Inside Workspace a 8)
    (cont : Cert n ⟨next,x.regs,x.flags,memStore x.ram a value⟩ Q) : Cert (n+1) x Q := by
  refine .issue site ip ?_ fun _ => ?_
  · change Inside Workspace (x.pc+11+d.signExtend 64) 8
    rw [ip,hd]; exact safe
  · change Cert n ⟨x.pc+11,x.regs,x.flags,
      memStore x.ram (x.pc+11+d.signExtend 64) (v.signExtend 64)⟩ Q
    rw [ip,hd,hf,hv]; exact cont

macro "direct_call " site:term:max " to " target:term:max " return " ret:term:max : tactic =>
  `(tactic| (refine Cert.call $site $target $ret (by decide +kernel) (by decide) (by decide) rfl ?_ ?_
             all_goals try direct_normalize))

macro "direct_jcc " site:term:max " to " target:term:max " else " fall:term:max : tactic =>
  `(tactic| (refine Cert.jcc $site $target $fall (by decide +kernel) (by decide) (by decide) rfl ?_
             all_goals try direct_normalize))

end Kernel.Proofs.Direct
