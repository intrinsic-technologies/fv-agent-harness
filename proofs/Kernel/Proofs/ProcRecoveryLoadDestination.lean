import Kernel.Proofs.ProcRecoveryLoadSelect
import Kernel.Proofs.HighCertRanges

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open UserMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

structure Destination (i : Fin 16) (d : Addr) (n : Nat) : Prop where
  lo : (c6iMetalLayout.slotBase i).toNat ≤ d.toNat
  hi : d.toNat+n ≤ (c6iMetalLayout.slotBase i).toNat + 0x2000000

variable {i : Fin 16} {d va len off filesz size done count : Addr} {n : Nat}
  {w : InitialWorld} {m : Ram}

theorem target (i : Fin 16) (a : CopyStep va len off filesz size done count) :
    Destination i (physical i (done+va)) count.toNat := by
  have lo : 0x100000000 ≤ (done+va).toNat := a.lower
  have hi : (done+va).toNat+count.toNat ≤ 0x102000000 := a.upper
  have sm : Small (done+va) := ⟨lo,by omega⟩
  constructor <;> rw [physical_nat i sm] <;> omega

theorem Destination.bound (a : Destination i d n) :
    d.toNat+n ≤ (c6iMetalLayout.slotBase i).toNat + c6iMetalLayout.slotSize i :=
  Nat.le_trans a.hi (Nat.add_le_add_left
    ((by decide : ∀ j : Fin 16, 0x2000000 ≤ c6iMetalLayout.slotSize j) i) _)

theorem Destination.high (a : Destination i d n) :
    BusMemory.High (HighCopy.kva d) d n := HighCopy.slot i a.lo a.bound

theorem Destination.shift (a : Destination i d n) : d >>> 32 ≠ 0#64 := by
  have : 2^32 ≤ d.toNat := a.high.lo
  bv_omega

theorem Destination.store (a : Destination i d n) (back : UserRun.SlotBacked m i) :
    HighCert.Store m (HighCopy.kva d) d n := HighCopy.slot_region a.lo a.bound back

theorem Destination.offKey (a : Destination i d n) (hw : valid w) : HighCert.OffKey w d n :=
  (HighCert.safeSlot hw a.lo a.bound).offKey

theorem Destination.log (a : Destination i d n) (k : Nat) (hk : k < n) (v : UInt8) :
    journal i (d+bump k) v := by
  have := a.high.hi
  have := a.lo
  have := a.hi
  unfold journal data Window bump
  rw [addr_sum _ _ (by omega)]
  omega

end Kernel.Proofs.Direct.ProcRecovery.Load
