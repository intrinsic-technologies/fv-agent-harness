import Kernel.Proofs.FlowCertSubmitTest
import Kernel.Proofs.FlowCertSubmitExit
import Kernel.Proofs.FlowCertQueueStackReply

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open NicExec

variable {x y : View} {r : Regs} {ret pc target : Addr}

theorem SubmitBranch.trans {z : View} (h : SubmitBranch pc x y)
    (next : SubmitBranch target y z) : SubmitBranch target x z :=
  ⟨next.ip,next.regs.trans h.regs,next.ram.trans h.ram⟩

theorem SubmitBranch.exit {v : Addr} {z : View} (h : SubmitBranch pc x y)
    (done : SubmitExit r ret v y z) : SubmitExit r ret v x z :=
  done.before (by rw [h.regs]; exact .refl _ _) h.ram

theorem submitFailed (ip : x.pc = 0x209f53) (sp : x.regs[4] = 0x123fdf0)
    (ax : x.regs[0].setWidth 32 = 0) (saved : SubmitSaved r ret x.ram)
    (low : ret.toNat < 2^30) : GuardCert 9 x (SubmitExit r ret 0 x) := by
  apply (submitTest ip).bind (m := 7)
  intro y branch
  have pc : y.pc = 0x209f7f := by simpa only [ax,ite_true] using branch.ip
  apply (submitFail pc (by rw [branch.regs,sp]) (branch.ram.symm ▸ saved) low).weaken
  exact fun _ done => branch.exit done

theorem submitDispatch (ip : x.pc = 0x209f53) (base : x.regs[14] = 0x123ff60)
    (ax : x.regs[0].setWidth 32 ≠ 0) (opcode : BitVec 8)
    (op : memLoad x.ram 0x123ff62 8 = opcode) :
    GuardCert 4 x (SubmitBranch (if opcode = 3 then 0x209f5e else 0x209f77) x) := by
  apply (submitTest ip).bind (m := 2)
  intro y branch
  have pc : y.pc = 0x209f57 := by simpa only [ite_eq_right ax] using branch.ip
  apply (submitOpcode pc (by rw [branch.regs,base]) opcode (by rw [branch.ram,op])).weaken
  exact fun _ next => branch.trans next

theorem submitCqClear (ip : x.pc = 0x209f5e) (bx : x.regs[3] = 0x123fed8)
    (zero : memLoad x.ram 0x123fee8 32 = 0) :
    GuardCert 2 x (SubmitBranch 0x209f64 x) := by
  apply GuardCert.atPc ip
  refine .issue ip209f5e rfl ?_ (fun _ => .nil) (fun _ => ?_)
  · change Inside Inputs (x.regs[3]+16) 4
    rw [bx]
    direct_guard []
  change GuardCert 1 ⟨0x209f62,x.regs,(cmpSpec (memLoad x.ram (x.regs[3]+16) 32) 0).store
    x.flags,x.ram⟩ _
  rw [bx,show (0x123fed8 : Addr) + 16 = 0x123fee8 by decide,zero]
  refine GuardCert.jcc ip209f62 0x209f7f 0x209f64 (by decide +kernel)
    (by decide) (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store]
  rfl

theorem submitJump {n len : Nat} {Q : View → Prop} {bs : List UInt8} {delta : Addr}
    (site : Site pc (Form.jump len bs delta)) (dest : Addr)
    (hd : pc + BitVec.ofNat 64 len + delta = dest) (low : dest.toNat < 2^30)
    (ip : x.pc = pc) (cont : GuardCert n {x with pc := dest} Q) : GuardCert (n+1) x Q := by
  refine .issue site ip ?_ (fun _ => .nil) fun _ => ?_
  · change (x.pc + BitVec.ofNat 64 len + delta).toNat < 2^30
    rw [ip,hd]
    exact low
  · change GuardCert n {x with pc := x.pc + BitVec.ofNat 64 len + delta} Q
    rw [ip,hd]
    exact cont

end Kernel.Proofs.Direct.FlowCert
