import Kernel.Proofs.SysTransitionAbi
import Kernel.Proofs.RandomRunStack

namespace Kernel.Proofs.Direct.SlotModel.RandomRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {i : Fin 16} {x y : View}

structure Entered (i : Fin 16) (x y : View) : Prop where
  caller : Direct.RandomRun.Caller y
  proc : y.regs[7] = Transport.proc KernelLinkMap.pinned i
  dst : y.regs[6] = SysTransition.saved x 0x248
  len : y.regs[2] = SysTransition.saved x 0x250
  keep : KeepsRegs [0,1,2,6,8,9] x.regs y.regs
  frame : Frame (fun p => ¬Window 0x123ff10 8 p) x.ram y.ram

theorem entered (call : SysTransition.Caller i 0x200cae x) (sp : x.regs[4] = 0x123ff18)
    (h : SysTransition.Handler x 33 0x200cae y) : Entered i x y := by
  have top := (h.keep 4 (by decide) (by decide)).trans sp
  have args := h.args 0
  refine ⟨⟨h.pc,top,?_⟩,(h.keep 7 (by decide) (by decide)).trans call.proc,
    args.2.1,args.2.2.1,h.keep,?_⟩
  · rw [← top]; exact h.word
  · rw [h.mem,SysTransition.pushed,sp]
    exact away _ 0x123ff10 _ (by decide) (fun _ hp p => p hp)

end Kernel.Proofs.Direct.SlotModel.RandomRun
