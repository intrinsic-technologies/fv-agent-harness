import Kernel.Proofs.UserAllocRunAnon
import Kernel.Proofs.UserAllocRunEpilogue

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.UserAlloc (WrapperPost)
open Unmap (chooseCost highCost finishCost result Returned EffectOn)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def munmapCost (s : Fin 16) (x : View) :=
  (if x.regs[6].toNat % 4096 = 0 then (if x.regs[2] = 0 then 10 else 9) else 8) +
    if x.regs[6].toNat % 4096 = 0 ∧ x.regs[2] ≠ 0 then
      chooseCost s x + finishCost s x.regs[6] x.regs[2] x.ram
    else 0

def munmapResult (s : Fin 16) (a n : Addr) : Addr :=
  if a.toNat % 4096 = 0 ∧ n ≠ 0 then result s a n else 0xffffffffffffffea

variable {s : Fin 16} {x y z : View} {v : Addr}

theorem wrapperFrame (h : WrapperPost s x y) :
    Frame (fun p => ¬ Window 0x123fe18 256 p) x.ram y.ram := by
  apply h.frame.mono
  intro p hp
  unfold Window at hp ⊢
  omega

theorem Unmap.Returned.wrapper (r : Returned s y v z) (h : WrapperPost s x y) :
    Returned s x v z := by
  have e : EffectOn s x.ram y.ram := EffectOn.scratch (wrapperFrame h)
  exact ⟨r.pc,r.sp,r.value,r.bx.trans (h.regs 3 (by decide) (by decide)),
    r.bp.trans (h.regs 5 (by decide) (by decide)),
    r.r12.trans (h.regs 12 (by decide) (by decide)),
    r.r13.trans (h.regs 13 (by decide) (by decide)),
    r.r14.trans (h.regs 14 (by decide) (by decide)),
    r.r15.trans (h.regs 15 (by decide) (by decide)),
    e.frame.trans r.effect.frame,fun img => r.effect.image (e.image img)⟩

theorem wrapperCost (h : WrapperPost s x y) : chooseCost s y = chooseCost s x := by
  unfold chooseCost highCost
  rw [h.regs 6 (by decide) (by decide),h.regs 2 (by decide) (by decide)]

end Kernel.Proofs.Direct.SlotModel.UserAlloc
