import Kernel.Proofs.PrepCopyLoop
import Kernel.Proofs.LoaderSpanEntry

namespace Kernel.Proofs.Direct.PrepCopy
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {m r : Ram} {s ret dst d a : Addr} {n : Nat} {x y : View} {P : Addr → Prop}

theorem Copied.image (h : Copied m r d a n) (fit : d.toNat+n ≤ 2^64) :
    LoaderSpan.Contents r d (ramReadBytes m a n) := by
  have size := LoaderSpan.read_size m a n
  apply LoaderSpan.Contents.of_bytes (by omega)
  intro i hi
  have read : ramReadBytes m a (ramReadBytes m a n).size = ramReadBytes m a n := by rw [size]
  have byte := LoaderSpan.read_get read i hi
  rw [← byte]
  exact h i (by omega)

end Kernel.Proofs.Direct.PrepCopy
