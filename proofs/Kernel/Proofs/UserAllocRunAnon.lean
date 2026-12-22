import Kernel.Proofs.UserAllocRunDecision
import Kernel.Proofs.UserAllocRunRangeCost

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Unmap
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.PageTable
open Kernel.Proofs.Direct.UserAlloc (pageUp hugeUp indexOf4K indexOf2M munmapSpan4K munmapSpan2M)
open Kernel.Proofs.Direct.UserAlloc.Unmap (fits Call)
open Kernel.Proofs.Direct.UserMap (current)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def finishCost (s : Fin 16) (a n : Addr) (m : Ram) : Nat :=
  if fits a n then
    (plain4K s (indexOf4K a) (indexOf4K (pageUp n + a)) m + if current m s then 2 else 0) + 8
  else if fitsHuge s a n then
    (plain2M s (indexOf2M a) (indexOf2M (hugeUp n + a)) m + if current m s then 2 else 0) + 7
  else 6

def result (s : Fin 16) (a n : Addr) : Addr :=
  if fits a n ∨ fitsHuge s a n then 0 else 0xffffffffffffffea

variable {s : Fin 16} {x y : View} {m : Ram}

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Unmap
