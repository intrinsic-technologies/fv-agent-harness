import Kernel.Proofs.HighCopyChunks
import Kernel.Proofs.RandomRunIsolation
import Kernel.Proofs.RandomRunCopy

namespace Kernel.Proofs.Direct.SlotModel.RandomRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable
open Kernel.Proofs.Direct.RandomRun (capped capped_bound protectedByCopy)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {i : Fin 16} {x y z : View} {va raw : Addr} {m r : Ram} {n : Nat}

theorem countNat (raw : Addr) : (bump (capped raw)).toNat = capped raw := by
  have := capped_bound raw
  exact addr_nat (by omega)

theorem bufferInside (raw : Addr) : Inside Inputs 0x629980 (capped raw) := by
  have := capped_bound raw
  refine ⟨?_,by decide,?_⟩
  · change 0x629980 + capped raw ≤ 2^30
    omega
  · intro p lo hi
    change 0x629980 ≤ p.toNat at lo
    change p.toNat < 0x629980 + capped raw at hi
    exact .inl (.inl ⟨by omega,by omega⟩)

theorem bufferStable (raw : Addr) :
    Direct.HighCopy.Stable (fun _ => False) 0x629980 (bump (capped raw)).toNat := by
  rw [countNat]
  exact Direct.HighCopy.input_stable (bufferInside raw)

theorem rxJournal {p : Addr} {v : UInt8}
    (log : Direct.HighCopy.RxLog m i va 0x629980 n p v) : UserWrite i p v := by
  obtain ⟨_,_,access,_⟩ := log
  exact userWrite access v

end Kernel.Proofs.Direct.SlotModel.RandomRun
