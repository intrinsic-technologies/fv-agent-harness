import Kernel.Proofs.ProcessOutsideClockKeep
import Kernel.Proofs.VisitRandomCallPaired

namespace Kernel.Proofs.Direct.ProcessOutside.Random
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open SlotModel.StackCopy (PhysKeep)
open ProcessOutside.Clock (Keep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem counter : 0x629300 ≤ (0x629960 : Addr).toNat := by decide

theorem stateWord {i : Nat} (hi : i < 8) : 0x629300 ≤ (Rng.dst i).toNat := by
  unfold Rng.dst
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem output {j n : Nat} (hj : j < n) (hn : n ≤ 4096) :
    0x629300 ≤ (bump j + 0x629980#64).toNat := by
  unfold bump
  rw [BitVec.add_comm,addr_sum (0x629980#64) j (by simp; omega),
    show (0x629980#64).toNat = 0x629980 by rfl]
  omega

theorem buffer {k : Nat} (hk : k < 4096) : ¬ Keep (0x629980 + bump k) := by
  rintro (phys|files)
  · exact SlotModel.HighCert.stackPhysKeep_buffer hk phys
  have range := ScheduleProof.Wait.records files
  unfold FsRun.Records at range
  unfold bump at range
  rw [addr_sum 0x629980 k (by simp; omega),
    show (0x629980 : Addr).toNat = 0x629980 by rfl] at range
  omega

theorem store {a : Addr} {k : Nat} {v : BitVec k} (lo : 0x222ae0 ≤ a.toNat)
    (hi : a.toNat + k/8 ≤ 0x62a988) (gap : a.toNat + k/8 ≤ 0x629968 ∨ 0x629978 ≤ a.toNat)
    (low : 0x629300 ≤ a.toNat) :
    ∀ p b, (p,b) ∈ (Write.store a v).journal → ¬ Keep p := by
  rintro p b mem (phys|files)
  · exact PhysKeep.store_data lo hi gap p b mem phys
  obtain ⟨j,hj,rfl,_⟩ := (BusMemory.entry_iff a p v b).mp mem
  have range := ScheduleProof.Wait.records files
  unfold FsRun.Records at range
  rw [addr_sum _ _ (by omega)] at range
  omega

theorem widen {p : Addr} (hp : NetRun.DenialVisit.Widen SlotModel.SysTransition.ParkKeep p) :
    Keep p := .inl (SlotModel.RandomRow.widen_phys hp)

end Kernel.Proofs.Direct.ProcessOutside.Random
