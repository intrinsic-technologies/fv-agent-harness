import Kernel.Proofs.ScheduleRunRoundSelf
import Kernel.Proofs.RunGuardRecurring
import Kernel.Proofs.AssemblySliceCostSplit
import Kernel.Proofs.FlowCertAssemblyPeerSelect
import Kernel.Proofs.FlowCertAssemblyPeerRestore
import Kernel.Proofs.ProcessDescriptorsExit
import Kernel.Proofs.BootContinuationRecurring

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (FreshGetpid PeerImage PeerReply PeerFrame LaterUser)
open SlotModel.Schedule (roundSlot successor skipWord stateWord RunAt)
open SlotModel.SysTransition (RetryWords)
open ProcessRun (field field_load lm)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {j k n cost d : Nat} {i v : Fin 16} {ip : Addr}

theorem firstProbe (m : Ram) (first count : Nat) :
    (∀ a < count, skipWord m (roundSlot first a)) ∨
    ∃ d < count, (∀ a < d, skipWord m (roundSlot first a)) ∧
      (stateWord m (roundSlot first d) = 2 ∨ stateWord m (roundSlot first d) = 1) := by
  induction count with
  | zero => exact .inl fun _ h => by omega
  | succ n ih =>
    rcases ih with skip | ⟨d,lt,prior,hit⟩
    · by_cases blocked : stateWord m (roundSlot first n) = 2
      · exact .inr ⟨n,by omega,skip,.inl blocked⟩
      by_cases run : stateWord m (roundSlot first n) = 1
      · exact .inr ⟨n,by omega,skip,.inr run⟩
      left
      intro a lt
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with before | rfl
      · exact skip a before
      · exact ⟨blocked,run⟩
    · exact .inr ⟨d,by omega,prior,hit⟩

theorem earlierSlot (ne : v ≠ i) : ∃ d < 15, roundSlot (i.val+1) d = v := by
  by_cases lt : i.val < v.val
  · refine ⟨v.val-i.val-1,by omega,Fin.ext ?_⟩
    change (i.val+1+(v.val-i.val-1))%16 = v.val
    omega
  have diff : v.val ≠ i.val := fun h => ne (Fin.ext h)
  refine ⟨v.val+15-i.val,by omega,Fin.ext ?_⟩
  change (i.val+1+(v.val+15-i.val))%16 = v.val
  omega

structure BlockedPeer (i v : Fin 16) (d : Nat) (x : PlatformState) : Prop where
  ne : i ≠ v
  lt : d < 15
  slot : roundSlot (i.val+1) d = v
  skip : ∀ a < d, skipWord x.cpu.external (roundSlot (i.val+1) a)
  waiting : stateWord x.cpu.external v = 2
  image : PeerImage x.cpu.external v
  saved : PeerReply x.cpu.external v
  retry : ∃ old, RetryWords v old x.cpu.external

end Kernel.Proofs.Direct.RunGuardCold
