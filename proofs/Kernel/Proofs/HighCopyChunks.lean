import Kernel.Proofs.HighCopyPosition
import Kernel.Proofs.HighCopySlotTransfers

namespace Kernel.Proofs.Direct.HighCopy
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

def RxLog (m : Ram) (slot : Fin 16) (va a : Addr) (n : Nat) (p : Addr) (v : UInt8) : Prop :=
  ∃ off < n, userByteAddress m slot (va.toNat+off) true p ∧ peek m (a+bump off) = some v

def TxLog (m : Ram) (slot : Fin 16) (va d : Addr) (n : Nat) (p : Addr) (v : UInt8) : Prop :=
  ∃ off < n, p = d+bump off ∧ userMappedByte m (va.toNat+off) v slot

variable {m r : Ram} {slot : Fin 16} {va d a p : Addr} {v : UInt8}
variable {off len n : Nat} {w : Bool}

theorem sub_window (bound : a.toNat+n ≤ 2^64) (fit : off+len ≤ n) :
    ∀ q, Window (a+bump off).toNat len q → Window a.toNat n q := by
  intro q range
  unfold Window bump at range
  rw [addr_sum _ _ (by omega)] at range
  unfold Window
  omega

theorem RxLog.of_journal (fit : off+len ≤ n) (size : len ≤ 4096 - (va.toNat+off)%4096)
    (access : userByteAddress m slot (va.toNat+off) true d)
    (bound : a.toNat+n ≤ 2^64) (fr : Frame (Window (a+bump off).toNat len) m r)
    (log : Journal r d (a+bump off) len p v) : RxLog m slot va a n p v := by
  obtain ⟨i,hi,rfl,get⟩ := log
  refine ⟨off+i,by omega,?_,?_⟩
  · rw [← Nat.add_assoc]
    exact chunk_byte access (by omega)
  · rw [← bump_add,← BitVec.add_assoc]
    have eq : (a+bump off).toNat = a.toNat+off := addr_sum _ _ (by omega)
    have range : Window (a+bump off).toNat len (a+bump off+bump i) := by
      have : (a+bump off+bump i).toNat = (a+bump off).toNat+i := addr_sum _ _ (by omega)
      unfold Window
      omega
    rw [← fr _ range]
    exact get

theorem TxLog.of_journal (fit : off+len ≤ n) (size : len ≤ 4096 - (va.toNat+off)%4096)
    (access : userByteAddress m slot (va.toNat+off) w a)
    (fr : Frame (Window a.toNat len) m r)
    (log : Journal r (d+bump off) a len p v) : TxLog m slot va d n p v := by
  obtain ⟨i,hi,rfl,get⟩ := log
  refine ⟨off+i,by omega,by rw [BitVec.add_assoc,bump_add],w,a+bump i,?_,?_⟩
  · rw [← Nat.add_assoc]
    exact chunk_byte access (by omega)
  · have bound := Nat.lt_of_lt_of_le (userByteAddress_in_slot access).2
      (c6iMetalLayout_slotBounds slot).2.1
    change peek m (a+bump i) = _
    have range : Window a.toNat len (a+bump i) := by
      unfold Window bump
      rw [addr_sum a i (by omega)]
      omega
    rw [← fr _ range]
    exact get

end Kernel.Proofs.Direct.HighCopy
