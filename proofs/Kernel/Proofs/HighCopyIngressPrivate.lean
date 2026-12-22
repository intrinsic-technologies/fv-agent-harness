import Kernel.Proofs.HighCopyIngressBacking
import Kernel.Proofs.NicAdminMacUser
import Kernel.Proofs.UserRunInterval
import Kernel.Proofs.IngressRunUser
import Kernel.Proofs.HighCertTrap
import Kernel.Proofs.NicAdminMacReduction
import Kernel.Proofs.NicExecIngressObserved

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b c d : PlatformState}
  {k l : Nat} {i : Fin 16} {o : StepObs} {P : Check}

omit [Kernel.Proofs.NetworkConfig] in
theorem PrivateBacked.ofReplays (edge : Edge e sig k c d o)
    (rep : MacLog.Replays e (raiseSignal (sig k) c)) (pre : PrivateBacked c.cpu.external) :
    PrivateBacked d.cpu.external :=
  fun p hp => SlotModel.HighCert.replayPresent edge rep p (pre p hp)

theorem PrivateBacked.ofChecked (chk : UserRun.Checked w e sig b k c i)
    (edge : Edge e sig k c d o) (pre : PrivateBacked c.cpu.external) :
    PrivateBacked d.cpu.external := by
  obtain ⟨t,bus,eq,_⟩ := retired_iff.mp edge
  subst eq
  exact (userBacked (chk.attempt.retired bus) pre (chk.kind t bus)).complete bus

def PrivateStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Check := fun k c _ _ =>
  (∃ i, c.cpu.CPL = 3 ∧ UserRun.Checked w e sig b k c i) ∨
    MacLog.Replays e (raiseSignal (sig k) c)

theorem PrivateStep.backed (step : PrivateStep w e sig b k c d o)
    (edge : Edge e sig k c d o) (pre : PrivateBacked c.cpu.external) :
    PrivateBacked d.cpu.external := by
  rcases step with ⟨_,_,chk⟩ | rep
  · exact .ofChecked chk edge pre
  · exact .ofReplays edge rep pre

def PrivatePresence : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState} {d t : Nat},
    Booted pin w e b → Kernel.Proofs.Checked.FirstUser (traceWith e sig b) d → d ≤ t → CoveredPrefix e sig b (t+1) →
    PrivateBacked (traceWith e sig b t).cpu.external →
    PrivateBacked (traceWith e sig b (t+1)).cpu.external

theorem privateBackedAt (presence : PrivatePresence) (hb : Booted pin w e b)
    (cov : CoveredPrefix e sig b k) : PrivateBacked (traceWith e sig b k).cpu.external := by
  by_cases user : ∃ t, t ≤ k ∧ (traceWith e sig b t).cpu.CPL = 3
  · obtain ⟨d,hd,first⟩ := firstUserUpTo (traceWith e sig b) k user
    have walk : ∀ n, d + n ≤ k → PrivateBacked (traceWith e sig b (d+n)).cpu.external := by
      intro n
      induction n with
      | zero => intro _; exact NicAdmin.Mac.firstBacked hb first
      | succ n ih =>
        intro le
        exact presence hb first (Nat.le_add_right d n) (cov.mono (by omega)) (ih (by omega))
    have done := walk (k - d) (by omega)
    rwa [show d + (k - d) = k by omega] at done
  · exact (NicAdmin.Mac.preUser hb fun t lt ring => user ⟨t,Nat.le_of_lt lt,ring⟩).2

theorem laterBackingOfPrivate (presence : PrivatePresence) : LaterBacking := by
  intro w e rx sig b k x y ctx _ _
  rw [← ctx.left.actual]
  exact privateBackedAt presence ctx.left.initial ctx.left.covered

end Kernel.Proofs.Direct.RunIngress
