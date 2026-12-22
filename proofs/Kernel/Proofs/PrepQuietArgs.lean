import Kernel.Proofs.PrepQuietStatus
import Kernel.Proofs.PrepQuietLoop

namespace Kernel.Proofs.Direct.PrepQuiet
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Clear (execute)
set_option autoImplicit false
set_option maxRecDepth 1024
set_option maxHeartbeats 350000

variable {x y : View} {m : Ram}

def arguments (x : View) (a : Sample) : View :=
  let dest := execute (Form.imm32 0xbf 0x800000) a x
  let len := execute (Form.imm32 0xba 0x4000) a dest
  execute (Form.xor32 0xf6) a len

structure Args (m : Ram) (x : View) : Prop where
  ip : x.pc = 0x20ae5a
  sp : x.regs[4] = 0x123fef0
  dst : x.regs[7] = 0x800000
  size : x.regs[2] = 0x4000
  zero : x.regs[6] = 0
  ram : x.ram = m

theorem prepare (ip : x.pc = 0x20ae4e) (sp : x.regs[4] = 0x123fef0) (a : Sample) :
    Args x.ram (arguments x a) := by
  refine ⟨?_,?_,?_,?_,?_,rfl⟩ <;>
    direct_regs [arguments,execute,Form.imm32,shortReg,Form.xor32,ip,sp]

def called (x : View) (a : Sample) := execute (Form.call 0xffffc091) a x

theorem Args.saved (h : Args m x) (a : Sample) :
    (called x a).ram = memStore m 0x123fee8 0x20ae5f#64 := by
  change memStore x.ram (x.regs[4]-8) (x.pc+5) = _
  rw [h.ip,h.sp,h.ram] <;> rfl

theorem Clear.zero_of_reg (h : x.regs[6] = 0) : Fill.value x = 0 := by
  apply UInt8.toBitVec_inj.mp
  change x.regs[6].setWidth 8 = 0#8
  rw [h] <;> decide +kernel

theorem called_sil (x : View) (a : Sample) : (called x a).regs[6] = x.regs[6] := by
  change (Vector.set x.regs 4 (x.regs[4]-8))[6] = x.regs[6]
  simp

theorem Args.zeroed (h : Args m x) (a : Sample) :
    Fill.value (called x a) = 0 :=
  Clear.zero_of_reg (x := called x a) ((called_sil x a).trans h.zero)

theorem Args.cleanup (h : Args m x) (a : Sample)
    (done : Clear.Post 0x123fee0 0x20ae5f 0x800000 0x800000 0x4000 (called x a) y) :
    Frame retained m y.ram ∧ LoaderSpan.Zeroed y.ram bootScratch := by
  have fr := done.frame
  rw [h.saved a] at fr
  have filled := done.filled
  rw [h.zeroed a] at filled
  exact ⟨cleanup_frame fr,cleanup_stage filled⟩

end Kernel.Proofs.Direct.PrepQuiet
