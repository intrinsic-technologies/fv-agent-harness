import Kernel.Proofs.FlowCertSubmitDispatch

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open NicExec

variable {x : View} {r : Regs} {ret : Addr}

theorem submitCqCheck (tx : Bool) (pc : x.pc = 0x209f64) (sp : x.regs[4] = 0x123fdf0)
    (base : x.regs[14] = 0x123ff60) (bx : x.regs[3] = 0x123fed8)
    (width : memLoad x.ram 0x123ff65 8 = if tx then 2 else 4)
    (idx : memLoad x.ram 0x123fee0 16 = if tx then 0 else 1)
    (saved : SubmitSaved r ret x.ram) (low : ret.toNat < 2^30) :
    GuardCert 12 x (SubmitExit r ret 1 x) := by
  change memLoad x.ram 0x123ff65#64 8 = _ at width
  change memLoad x.ram 0x123fee0#64 16 = _ at idx
  apply GuardCert.atPc pc
  guard_step ip209f64 with []
  refine GuardCert.issue ip209f66 rfl ?_ (fun _ => .nil) (fun _ => ?_)
  · memcmp_family_normalize [base]
    direct_guard []
  memcmp_family_normalize [base,width]
  guard_step ip209f6b with [Form.setByte,PrepCert.Form.setByte,PrepParams.byteWrite,
    StatusFlags.ofRFLAGS_store]
  refine GuardCert.issue ip209f6e rfl ?_ (fun _ => .nil) (fun _ => ?_)
  · memcmp_family_normalize [bx]
    direct_guard []
  memcmp_family_normalize [bx,idx]
  guard_step ip209f72 with [Form.setByte,PrepCert.Form.setByte,PrepParams.byteWrite,
    StatusFlags.ofRFLAGS_store]
  refine submitJump ip209f75 0x209f81 (by decide +kernel) (by decide) rfl ?_
  refine submitExitFrom (al := 1) saved low ?_ ?_ ?_ ?_ ?_
  · rfl
  · simp [sp]
  · simp only [Vector.getElem_set,ite_true]
    cases tx <;> rfl
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne.1]
  · rfl

theorem submitCq (tx : Bool) (ip : x.pc = 0x209f53) (sp : x.regs[4] = 0x123fdf0)
    (base : x.regs[14] = 0x123ff60) (bx : x.regs[3] = 0x123fed8)
    (ax : x.regs[0].setWidth 32 ≠ 0)
    (cmd : SubmitInput (if tx then txCqBytes else rxCqBytes) x.ram)
    (reply : CqStack (if tx then 0 else 1) x.ram)
    (saved : SubmitSaved r ret x.ram) (low : ret.toNat < 2^30) :
    GuardCert 18 x (SubmitExit r ret 1 x) := by
  have op : memLoad x.ram 0x123ff62 8 = 3 := by
    rw [cmd.opcode]
    cases tx <;> rfl
  have width : memLoad x.ram 0x123ff65 8 = if tx then 2 else 4 := by
    rw [cmd.width]
    cases tx <;> rfl
  apply (submitDispatch ip base ax 3 op).bind (m := 14)
  intro y branch
  have clear := submitCqClear (x := y) branch.ip (by rw [branch.regs,bx])
    (by rw [branch.ram,reply.clear])
  apply clear.bind (m := 12)
  intro z checked
  have h := branch.trans checked
  apply (submitCqCheck (x := z) tx h.ip (by rw [h.regs,sp]) (by rw [h.regs,base])
    (by rw [h.regs,bx]) (by rw [h.ram,width]) (by rw [h.ram,reply.index])
    (h.ram.symm ▸ saved) low).weaken
  exact fun _ done => h.exit done

end Kernel.Proofs.Direct.FlowCert
