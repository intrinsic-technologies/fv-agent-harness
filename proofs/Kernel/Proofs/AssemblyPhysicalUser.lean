import Kernel.Proofs.AssemblyDenialUser
import Kernel.Proofs.AssemblyPhysicalVisits
import Kernel.Proofs.AssemblyPassiveTx

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open SlotModel.NetRow (SentAt)
open ProcessRun (lm)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k : Nat} {v : Fin 16}

open DeferredTx (Retained)

theorem PhysicalStep.user {H : Invariant} (p : Here w e sig b k (traceWith e sig b k))
    (u : Assembly.User w e sig b k (traceWith e sig b k) v)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (log : UserRun.UserEdge w e sig b v k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k))
    (bal : Ledger w e sig b k) (clock : ClockCut e sig b k (traceWith e sig b k))
    (held : Retained w (traceWith e sig b) (obsWith e sig b) k)
    (advance : H w e sig b k (traceWith e sig b k) →
      H w e sig b (k+1) (traceWith e sig b (k+1))) :
    PhysicalStep H w e sig b k k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k) := by
  have attempt := (log.user u.cpu.ready.slot.user.cpl).1.attempt
  have sent := held.sent p.boot u.system.device.boundary edge attempt
  refine ⟨LocalStep.user p u edge log bal clock sent, ?_⟩
  rintro ⟨old,previous⟩
  obtain ⟨_,step,_⟩ := retired_iff.mp edge
  refine ⟨old.nic p.boot edge (.user (attempt.retired step)) ?_ (userService p u edge attempt),advance previous⟩
  unfold Tx.txDoorbellWrites
  rw [log.quiet.2.2]
  rfl

theorem Transfer.ofParked {s : TraceStates} {l : Nat} (kernel : (s k).cpu.CPL = 0)
    (parked : ∀ i, SlotModel.Schedule.stateWord (s k).cpu.external i ≠ 1) :
    Transfer s k l := by
  rintro i (refused | ⟨waiting,_⟩) _
  · have cpl := refused.1.1
    rw [kernel] at cpl
    contradiction
  · exact (parked i waiting.1).elim

end Kernel.Proofs.Direct.NetRun.DenialVisit
