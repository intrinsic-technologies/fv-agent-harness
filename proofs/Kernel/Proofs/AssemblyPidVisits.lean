import Kernel.Proofs.AssemblyPidInitial
import Kernel.Proofs.AssemblyClockCuts
import Kernel.Proofs.RunGuardAdminCountFirst
import Kernel.Proofs.ProcessRunFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open BootPair (VisitAt)
open RunGuardCold (adminPath)
open ProcessRun (RoleBytes RoleStep live_before role_eq)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k d : Nat} {i : Fin 16} {poll : Invariant} {s : TraceStates}

theorem PidRun.frame (h : PidRun s k)
    (roles : Frame RoleBytes (s k).cpu.external (s (k+1)).cpu.external)
    (counter : Frame (Window 0x20d1f4 4) (s k).cpu.external (s (k+1)).cpu.external) :
    PidRun s (k+1) :=
  h.kept (RoleStep.frame roles) counter
    (fun v => live_before (role_eq roles v (by decide) (by decide)))
    (.of_fields (.of_kept (.frame roles)) fun v _ _ => role_eq roles v (by decide) (by decide))

theorem PidRun.user (h : PidRun (traceWith e sig b) k)
    (step : UserRun.UserEdge w e sig b i k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k)) :
    PidRun (traceWith e sig b) (k+1) := by
  apply h.frame
  · apply step.frame.mono
    rintro p ⟨v,hp⟩
    left
    change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
    unfold Window at hp
    omega
  apply step.frame.mono
  intro p hp
  left
  change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
  unfold Window at hp
  omega

def PidCut (s : TraceStates) (k : Nat) :=
  (∃ j ≤ k, (s j).cpu.CPL = 3) → PidRun s k

end Kernel.Proofs.Direct.NetRun
