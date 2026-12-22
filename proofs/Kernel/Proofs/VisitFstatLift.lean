import Kernel.Proofs.VisitFstatOut
import Kernel.Proofs.VisitReadFreshAccess

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (PassiveBytes PassiveAccess PhysicalTick VisitInvariant
  AtCut)
open Kernel.Proofs.Direct.RunGuardCold (StrongParkTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b h : PlatformState} {i : Fin 16} {j l m t nr : Nat} {T : Check} {R : Resume.Post}

def BodyTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (i : Fin 16)
    (b : PlatformState) : Check :=
  fun k x y o => (∃ P, Direct.NetRun.DenialVisit.Leaf P w e sig k x y o) ∨
    (OutStep w e sig i k x y o ∧ StrongParkTick w e sig b k x y o)

theorem BodyTick.keep (hw : valid w) {k : Nat} {x y : PlatformState} {o : StepObs}
    (hit : BodyTick w e sig i b k x y o) :
    Frame SysTransition.GuardBytes x.cpu.external y.cpu.external ∧
      y.cpu.CR3 = x.cpu.CR3 ∧ y.cpu.CPL = 0 := by
  rcases hit with ⟨_,leaf⟩ | ⟨out,_⟩
  · exact ⟨leaf.1.1.frame.mono fun _ hp => .inr (.inl hp),leaf.1.1.kernel.root,
      leaf.1.1.kernel.priv.2⟩
  · exact ⟨(outPassive hw out).mono fun _ hp => .inl hp,out.1.1.1.root,out.1.1.1.priv.2⟩

theorem zeroAccess (hw : valid w) (cov : CoveredPrefix e sig b l)
    (req : Transport.request FsRun.lm pin (traceWith e sig b) j l nr)
    (proj : ∀ {k x y o}, T k x y o → BodyTick w e sig i b k x y o)
    (span : Span e sig T l (traceWith e sig b l) t (traceWith e sig b t)) :
    PassiveAccess e sig b t :=
  Direct.NetRun.DenialVisit.PassiveAccess.request
    (RunGuardCold.Fresh.VisitRead.requestSpan cov rfl req span fun hit => (proj hit).keep hw)

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit
