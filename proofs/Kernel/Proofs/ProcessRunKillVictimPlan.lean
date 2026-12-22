import Kernel.Proofs.ProcessRunKillVictimSaved
import Kernel.Proofs.FamilyExecCommitRetain

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessKill
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall PidStep Origin OrdinaryAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

omit [Kernel.Proofs.NetworkConfig] in
theorem callerInput {p : Fin 16} {q : Addr} (hq : Kill.CallerBytes p q) : Inputs q := by
  apply ProcessRun.Family.ExecCallerBytes.input
  have tf := Direct.Schedule.procTF_nat p
  have pp := p.isLt
  rcases hq with st | tf'
  · exact .inr (.inr (.inr (.inr (by unfold Window at st ⊢; omega))))
  · exact .inr (.inl ⟨p,by unfold Window at tf' ⊢; omega⟩)

structure VictimSaved (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j n : Nat) (i : Fin 16) (ip : Addr) (t : Nat) (l : Nat)
    (d : PlatformState) : Prop extends AtVictim w e sig b j n i ip t l d where
  saved : ∃ x y, OrdinaryAt (traceWith e sig b) j i x y ∧ Kill.Saved i x y d.cpu.external

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j n : Nat}
  {b : PlatformState} {i : Fin 16} {ip : Addr} {t : Nat}

end Kernel.Proofs.Direct.SlotModel.ProcessKill
