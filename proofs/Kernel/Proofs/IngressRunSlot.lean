import Kernel.Proofs.IngressRunGuard
import Kernel.Proofs.IngressRunRing
import Kernel.Proofs.SlotModel

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.PacketFilter
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000

namespace SlotModel
slot_rule IngressFilter.cmpRax_ok
slot_rule IngressFilter.ip207560
slot_rule IngressFilter.ip207564
slot_rule IngressFilter.ip20756a
slot_rule IngressFilter.ip2077d3
slot_rule IngressFilter.ip2077d5
slot_rule IngressFilter.guardBranch
slot_rule IngressFilter.guardCompare
slot_rule IngressFilter.lengthGuard
slot_rule IngressFilter.shortReturn
slot_rule IngressFilter.invalidLength

end SlotModel

namespace IngressFilter
variable {cfg : FilterConfig} {f : ByteArray} {x y z : View} {whole : Bool}

structure Returned (cfg : FilterConfig) (f : ByteArray) (x y : View) : Prop where
  pc : y.pc = 0x2097bd
  result : y.regs[0] = if (run cfg f).1 then 1 else 0
  sp : y.sp = x.sp + 8
  keep : KeepsRegs [0,1,4,7,8,9,10,11] x.regs y.regs
  frame : Frame Inputs x.ram y.ram

theorem Returned.after (h : Returned cfg f x y) (m : Matches y z) : Returned cfg f x z := by
  refine ⟨m.pc.trans h.pc,?_,?_,?_,h.frame.trans m.mem⟩
  · rw [m.regs,h.result]
  · have sp : z.sp = y.sp := by rw [View.sp,View.sp,View.reg,View.reg,m.regs]
    exact sp.trans h.sp
  · rw [m.regs]
    exact h.keep

theorem Rejected.returned (h : Rejected x y) (cfg : FilterConfig)
    (bad : ¬ (54 ≤ f.size ∧ f.size ≤ 1514)) : Returned cfg f x y := by
  have zero : (run cfg f).1 = false := by
    simp only [run,ite_eq_right bad]
  refine ⟨h.pc,?_,h.sp,h.keep.mono (by simp <;> grind),?_⟩
  · simp [h.result,zero]
  · rw [h.ram]
    exact .refl _

def maskAt (y : View) : BitVec 32 := y.regs[15].setWidth 32 &&& y.regs[0].setWidth 32

theorem Returned.mask (h : Returned cfg f x y)
    (flag : x.regs[15] = if whole then 1 else 0) :
    maskAt y = decision whole (run cfg f).1 := by
  rw [maskAt,h.keep 15 (by decide) (by decide),flag,h.result]
  cases whole <;> cases (run cfg f).1 <;> rfl

end IngressFilter

namespace RunIngress
open IngressFilter

variable [Kernel.Proofs.NetworkConfig]

theorem ReadPair.caller {w : InitialWorld} {x y : PlatformState} {p : Nat}
    {c d : Ena.RxCompletion} {f g : ByteArray} {whole : Bool} {a b l r : View}
    (h : ReadPair w x y p c d f g whole)
    (left : Returned (effectiveCfg pin w.deviceMac) f a l)
    (right : Returned (effectiveCfg pin w.deviceMac) g b r)
    (fl : a.regs[15] = if whole then 1 else 0)
    (fr : b.regs[15] = if whole then 1 else 0) :
    maskAt l = maskAt r ∧ (maskAt l ≠ 0 → f = g ∧ accept w f = true) := by
  rw [left.mask fl,right.mask fr]
  exact ⟨h.verdict,h.copy⟩

end RunIngress
end Kernel.Proofs.Direct
