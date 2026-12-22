import Kernel.Proofs.PrepQuietBytes
import Kernel.Proofs.PrepRamPool

namespace Kernel.Proofs.Direct.PrepQuiet.Clear
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 450000

variable {x y : View} {m : Ram} {s ret dst p : Addr} {n : Nat} {P : Addr → Prop}

theorem Post.erase_frame (h : Post s ret dst p n x y) (zero : Fill.value x = 0)
    (bound : p.toNat+n ≤ 2^64) (before : Frame P m x.ram) (stack : Apart P s 8) :
    Frame P (ramWriteZeros m p n) y.ram := by
  intro q hq
  rw [h.erase zero bound q (by have := stack.2 q hq; unfold Window; omega)]
  rw [writeZeros_eq,writeZeros_eq,peek_put _ _ _ _ _ bound,peek_put _ _ _ _ _ bound]
  split
  · rfl
  · exact before q hq

theorem Post.after_call (h : Post s ret dst p n x y) (zero : Fill.value x = 0)
    (bound : p.toNat+n ≤ 2^64) (stack : Apart P s 16)
    (call : x.ram = memStore m (s+8) ret) :
    Frame P (ramWriteZeros m p n) y.ram := by
  refine h.erase_frame zero bound ?_ (stack.first 8 (by decide))
  rw [call]
  have out : Apart P (s+8) 8 := stack.sub 8 8 (by decide) (by decide)
  refine Frame.afterWrite _ _ _ (Frame.refl _) out.1 ?_
  intro q hq lo hi
  have := out.2 q hq
  omega

end Kernel.Proofs.Direct.PrepQuiet.Clear
