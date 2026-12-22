import Kernel.Proofs.ProcessRunPendingLive
import Kernel.Proofs.ProcessRunKillVictimInactive
import Kernel.Proofs.ProcessRunKillVictimPlan
import Kernel.Proofs.PrepMsrKillResult
import Kernel.Proofs.ProcessRunKillVictimTail

namespace Kernel.Proofs.Direct.SlotModel.ProcessKill
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall OutsideCall)
open Kernel.Proofs.Direct.SlotModel.Schedule (HeldBytes ParkedBytes Parked)
open Direct.Schedule (procTF procTF_nat OutsideTF)
open NetRun.Denial (Pending)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

def Survive (i : Fin 16) (t : Nat) (m n : Ram) : Prop :=
  ∀ u : Fin 16, u ≠ i → u.val ≠ t → Kill.stateWord m u = 1 → Pending u m →
    Kill.stateWord n u = 1 ∧ Pending u n

theorem Survive.trans {i : Fin 16} {t : Nat} {m n r : Ram} (a : Survive i t m n)
    (c : Survive i t n r) : Survive i t m r :=
  fun u ne nt run p => let q := a u ne nt run p; c u ne nt q.1 q.2

theorem Survive.held {i : Fin 16} {t : Nat} {m n : Ram}
    (fr : ∀ u, u ≠ i → Frame (HeldBytes u) m n) : Survive i t m n :=
  fun u ne _ run p =>
    ⟨((fr u ne).mono (Q := ParkedBytes u) fun _ hp => SlotModel.Schedule.HeldBytes.ofParked hp).load
      (SlotModel.Schedule.ParkedBytes.state u) |>.trans run,p.held (fr u ne)⟩

theorem held_outside {i u : Fin 16} (ne : u ≠ i) {q : Addr} (hq : HeldBytes u q) :
    OutsideCall i q ∧ ¬ Window 0x123fee0 56 q ∧ ¬ Window 0x123fed8 8 q := by
  have diff : u.val ≠ i.val := fun eq => ne (Fin.ext eq)
  have tfi := procTF_nat i
  have tfu := procTF_nat u
  have iu := u.isLt
  unfold HeldBytes BootPT.area Window at hq
  unfold OutsideCall OutsideTF Window
  omega

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j n : Nat}
  {b : PlatformState} {i : Fin 16} {ip : Addr} {t : Nat}

end Kernel.Proofs.Direct.SlotModel.ProcessKill
