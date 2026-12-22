import Kernel.Proofs.RunNmiAtUser

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunNmi
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {b c d start : PlatformState} {e : PlatformEnv} {w : InitialWorld}
variable {sig : SignalSchedule} {k j n : Nat} {o r : StepObs} {i : Fin 16}
variable {I : Invariant}

def AtSlot (i : Fin 16) : Invariant := fun w _ sig _ k x => UserRun.AtUser w sig k i x

theorem UserRoundTrip.nextBoundary (p : UserRoundTrip i w e sig k b d c o r)
    (cur : Resume.Boundary (RunPrefix I) w e sig start k b) (old : UserRun.AtUser w sig k i b) :
    Resume.Boundary (RunPrefix (AtSlot i)) w e sig start (k+2) c := by
  obtain ⟨cov,_,_,atC,_⟩ := p.trip.actual cur.atIndex cur.covered
  exact ⟨cur.boot,cov,atC,⟨cur.inv.1.trans p.detour.span,p.atUser old⟩,
    ⟨cur.intact.frame.trans (p.runEnter.frame.trans p.runLeave.frame),
      p.resumeControl.text,p.resumeControl.masked⟩,
    p.trip.leave.timing.2.2.1.trans (p.trip.enter.timing.2.2.1.trans cur.cfg)⟩

inductive UserPauses (i : Fin 16) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) :
    Nat → PlatformState → Nat → PlatformState → Prop
  | nil (k : Nat) (b : PlatformState) : UserPauses i w e sig k b k b
  | cons {k j : Nat} {b d c z : PlatformState} {o r : StepObs} :
      UserRoundTrip i w e sig k b d c o r → UserPauses i w e sig (k+2) c j z →
      UserPauses i w e sig k b j z

theorem UserPauses.span {P : Check} (p : UserPauses i w e sig k b j c)
    (first : ∀ {l a x y s v}, UserRoundTrip i w e sig l a x y s v → P l a x s)
    (second : ∀ {l a x y s v}, UserRoundTrip i w e sig l a x y s v → P (l+1) x y v) :
    Span e sig P k b j c := by
  induction p with
  | nil => exact .zero _ _
  | cons trip _ rest => exact (trip.trip.detour (P := P) (first trip) (second trip)).span.trans rest

theorem UserPauses.replay (p : UserPauses i w e sig k b j c) :
    Span e sig (fun l x y s => RunEdge w e sig l x y s ∧ BootPair.ModelReplay w e sig l x) k b j c :=
  p.span (fun q => ⟨q.runEnter,q.modelEnter⟩) (fun q => ⟨q.runLeave,q.modelLeave⟩)

theorem UserPauses.tables (p : UserPauses i w e sig k b j c) : UserRun.TableFrame b c := by
  induction p with
  | nil => exact Frame.refl _
  | cons trip _ rest =>
    exact (UserRun.TableFrame.stable trip.arrival.world trip.trip.restore.frame).trans rest

theorem UserPauses.rip (p : UserPauses i w e sig k b j c) : c.cpu.RIP = b.cpu.RIP := by
  induction p with
  | nil => rfl
  | cons trip _ rest => exact rest.trans trip.trip.restore.resumes.2.1

end Kernel.Proofs.Direct.RunNmi
