import Kernel.Proofs.TrapLandingRequest
import Kernel.Proofs.LoaderBoundaryAvoid

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug.Logged
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.LoaderBoundary (Avoids AvoidCert)
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 8192
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {k n : Nat} {i : Fin 16} {ip sp fl : Addr} {o : StepObs}
variable {a b c : PlatformState} {t : BusCpu} {eff : Effect}

theorem delivery (h : UserRun.DebugEntry w e sig k i a) :
    RunMac.BeforeStore e (raiseSignal (sig k) a) := by
  apply RunMac.BeforeStore.high
  · apply MacLog.Replays.ofGenerated h.retirement.step
    unfold UserFault.debugResult
    rw [UserFault.kernel_external]
    exact generated _ _
  intro p v hit
  rcases h.retirement.stores p v hit with slot | trap | nmi
  · exact Nat.le_trans (by decide) (UserState.slot_high slot).1
  · change (0x123ffd0 ≤ p.toNat ∧ p.toNat < 0x1240000) ∨
      (0x121ffd0 ≤ p.toNat ∧ p.toNat < 0x1220000) at trap
    omega
  · rw [InterruptFrame.inside] at nmi
    omega

theorem resume (r : Resumed w e a sp fl b o) : RunMac.BeforeStore e a := by
  apply RunMac.BeforeStore.high r.iret.replays
  rw [r.iret.bus.stores]
  intro _ _ mem
  cases mem

def Site (pc : Addr) (op : Form) : Prop :=
  Trap.Site pc op ∧ ∀ s, (op.book s).MXCSR = s.MXCSR

abbrev Stub := AvoidCert Inputs Site

omit [Kernel.Proofs.NetworkConfig] in
theorem write (a : Addr) (v : Addr) (lo : 0x121ffd0 ≤ a.toNat) (hi : a.toNat ≤ 0x121fff8) :
    Avoids Inputs (Write.store a v).journal := by
  refine .store (.store ?_ ?_) ?_ (by omega)
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · intro p win hp
    unfold Window at win
    unfold Inputs Direct.Workspace InitialArg inData BootPT.area inBSS ModuleInput at hp
    omega

end Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug.Logged
