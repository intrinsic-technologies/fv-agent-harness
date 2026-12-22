import Kernel.Proofs.ColdGuardRngSession
import Kernel.Proofs.IngressRunSetup
import Kernel.Proofs.NicExecResponse
import Kernel.Proofs.NicAdminReadPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ColdGuard
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 520000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {model a c : PlatformState} {i j k l : Nat} {m n : Ram} {p : Addr} {o : StepObs}

omit [Kernel.Proofs.NetworkConfig] in
theorem SessionByte.preserved (hp : SessionByte p) (hw : valid w) : NicExec.Preserved w p := by
  refine ⟨Inputs.stable hw hp.inputs,hp.offDevice hw,?_⟩
  unfold SessionByte Window at hp
  unfold Window
  omega

namespace Session

omit [Kernel.Proofs.NetworkConfig] in
theorem preserved (h : Session e sig model k m) (hw : valid w)
    (fr : Frame (NicExec.Preserved w) m n) : Session e sig model k n :=
  h.frame (fr.mono fun _ hp => hp.preserved hw)

omit [Kernel.Proofs.NetworkConfig] in
theorem stable (h : Session e sig model k m) (hw : valid w)
    (fr : Frame (Resume.StableByte w) m n) : Session e sig model k n :=
  h.frame (fr.mono fun _ hp => Inputs.stable hw hp.inputs)

theorem beforeBar (h : Session e sig model k a.cpu.external)
    (before : NicExec.BeforeBar w e a c) : Session e sig model k c.cpu.external := by
  apply h.frame
  apply before.frame.mono
  intro p hp
  have pr := hp.preserved before.ready.cpu.world
  exact ⟨pr.1,pr.offSetup⟩

theorem response (h : Session e sig model k a.cpu.external)
    (out : NicExec.ReadSequence w e a c) : Session e sig model k c.cpu.external :=
  h.preserved out.ready.cpu.world out.frame

private theorem pausedFrame (irq : NicBar.Interruption w e sig i a c o) :
    Frame (Resume.StableByte w) a.cpu.external c.cpu.external := by
  cases irq with
  | enter _ trip =>
    have save := Nmi.enter_frame e (raiseSignal (sig i) a)
    rw [(raised_fields (sig i) a).2.2.2.2.1] at save
    exact (save.mono fun _ hp => hp.1).trans (trip.enter.frame.mono fun _ hp => hp.2)
  | @leave t b _ _ _ _ trip =>
    have restore : (Nmi.restoreCpu e sig t b a).external.ram = a.cpu.external :=
      (raised_fields (sig (t+1)) a).2.2.2.2.1
    have fr := trip.leave.frame
    rw [restore] at fr
    exact fr.mono fun _ hp => hp.2

theorem barStep (h : Session e sig model k a.cpu.external) (hw : valid w)
    (edge : NicBar.Checked w e sig i a c o) : Session e sig model k c.cpu.external := by
  rcases edge with irq | ⟨_,_,_,write⟩
  · exact h.stable hw (pausedFrame irq)
  · exact h.frame (write.frame.mono fun _ hp => hp.offDevice hw)

theorem barTrace (h : Session e sig model k a.cpu.external) (hw : valid w)
    (path : Span e sig (NicBar.Checked w e sig) i a j c)
    (atI : traceWith e sig model i = a) (cov : CoveredPrefix e sig model i) :
    ∀ t, i ≤ t → t ≤ j → Session e sig model k (traceWith e sig model t).cpu.external := by
  have checks := (path.traced atI cov).2.2
  have init : Session e sig model k (traceWith e sig model i).cpu.external := by rw [atI]; exact h
  intro t
  induction t with
  | zero =>
    intro lo _
    rw [show i = 0 by omega] at init
    exact init
  | succ t ih =>
    intro lo hi
    rcases Nat.eq_or_lt_of_le lo with eq | lt
    · rw [← eq]
      exact init
    · exact (ih (by omega) (by omega)).barStep hw (checks t (by omega) hi)

end Session
end Kernel.Proofs.Direct.ColdGuard
