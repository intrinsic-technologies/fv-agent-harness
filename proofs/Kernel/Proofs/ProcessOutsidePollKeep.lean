import Kernel.Proofs.ProcessOutsideWaitKeep
import Kernel.Proofs.FamilyVectorsPollReap

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open SlotModel.SysTransition
open SlotModel.SysSeek (ReadByte)
open NetRun.DenialVisit (PassiveBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

def Extra (p : Addr) : Prop := PassiveBytes p ∨ ReadByte p
def Keep (p : Addr) : Prop := ParkKeep p ∨ Extra p
def KeepZero (p : Addr) : Prop := ParkKeep p ∨ Extra p ∨ SavedFrame 0 p

variable {p : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem bounds (hp : Keep p) : 0x20c3c0 ≤ p.toNat ∧ p.toNat < 0x62a9e2 := by
  rcases hp with park | pass | file
  · exact WideKeep.bounds (.inl park)
  · exact WideKeep.bounds (.inr pass)
  exact Wait.bounds (.inr file)

omit [Kernel.Proofs.NetworkConfig] in
theorem zeroBounds (hp : KeepZero p) : 0x20c3c0 ≤ p.toNat ∧ p.toNat < 0x62a9e2 := by
  rcases hp with park | extra | saved
  · exact bounds (.inl park)
  · exact bounds (.inr extra)
  exact PollServiceKeep.bounds (.inr (.inr saved))

omit [Kernel.Proofs.NetworkConfig] in
theorem deadline {a : Addr} {k : Nat} {w : BitVec k} (i : Fin 16)
    (ha : a.toNat = 0x20d210 + 912 * i.val + 768) (hk : k/8 ≤ 8) :
    ∀ p b, (p,b) ∈ (Write.store a w).journal → ¬ Keep p := by
  rintro p b mem (park | pass | file)
  · exact SlotModel.Borrow.Poll.store_widen i ha hk p b mem (.inl park)
  · exact SlotModel.Borrow.Poll.store_widen i ha hk p b mem (.inr pass)
  obtain ⟨j,hj,rfl,_⟩ := (BusMemory.entry_iff a p w b).mp mem
  have := i.isLt
  have pe : (a + BitVec.ofNat 64 j).toNat = 0x20d210 + 912 * i.val + 768 + j := by
    rw [addr_sum _ _ (by omega),ha]
  rcases file with ((hint | metaBytes) | ⟨u,fd⟩ | ⟨d,row⟩ | ⟨q,pipe⟩) | off
  · unfold Window at hint
    omega
  · omega
  · unfold Window at fd
    by_cases u.val < i.val <;> omega
  · unfold Window at row
    omega
  · unfold Window at pipe
    omega
  omega

end Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Poll

set_option maxRecDepth 30000
set_option maxHeartbeats 6500000
copy_replay Kernel.Proofs.OutsidePoll [
  Kernel.Proofs.Direct.NetRun.DenialVisit.PassiveBytes =>
    Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Poll.Extra,
  Kernel.Proofs.Direct.SlotModel.SysTransition.WideKeep =>
    Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Poll.Keep,
  Kernel.Proofs.Direct.SlotModel.SysTransition.PollServiceKeep =>
    Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Poll.KeepZero,
  Kernel.Proofs.Direct.SlotModel.SysTransition.WideKeep.bounds =>
    Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Poll.bounds,
  Kernel.Proofs.Direct.SlotModel.SysTransition.PollServiceKeep.bounds =>
    Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Poll.zeroBounds,
  Kernel.Proofs.Direct.SlotModel.Borrow.Poll.store_widen =>
    Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Poll.deadline
] in Kernel.Proofs.Direct.SlotModel.Borrow.Poll.pollStrongZeroXZR
  Kernel.Proofs.Direct.SlotModel.Borrow.Poll.pollStrongSlotSR
