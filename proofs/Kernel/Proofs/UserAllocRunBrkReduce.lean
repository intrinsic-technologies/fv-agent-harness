import Kernel.Proofs.UserAllocRunBrkShrink

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Brk
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun (entryAddr)
open Kernel.Proofs.Direct.UserAlloc (BrkBounds brkCur)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def grows (s : Fin 16) (x : View) :=
  allowed s x ∧ (oldTop s x).toNat < (newTop x).toNat

def value (s : Fin 16) (x : View) := if allowed s x then x.regs[6] else brkCur x.ram s

def reduceCost (s : Fin 16) (x : View) :=
  guardCost x + if allowed s x then
      8 + (1 + ((if (oldTop s x).toNat ≤ (newTop x).toNat then 0 else shrinkCost s x) + 10))
    else 10

variable {s : Fin 16} {x y : View}

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Brk
