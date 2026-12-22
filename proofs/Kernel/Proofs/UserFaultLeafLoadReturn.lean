import Kernel.Proofs.UserFaultLeafLoadInstall
import Kernel.Proofs.RunGuardPhysicalReturnLocal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here)
open Assembly.Slice (LaterUser)
open NetRun.DenialVisit (ServiceCut Waiting freshAnswer savedAnswer)
open SlotModel.Schedule (stateWord modeAddr)
open SlotModel.SysTransition (SavedFrame FastResult procWord CanResume)
open SlotModel.FaultDispatch (RestorePoint SavedReturn)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a z f : PlatformState} {j n q l : Nat} {v : Fin 16} {ret entry sp : Addr} {T : Check}
  {V : Resume.Post}

theorem knownReturn (cpu : ∀ {k a c o}, Edge e sig k a c o → T k a c o →
      RunService.GuardedCpu w e sig k a c o) (rf : ReturnFacts w T)
    (hb : Booted pin w e b) (actual : traceWith e sig b j = a) (ready : RankedVisitInputs a)
    (path : Resume.PlanCost e sig T n j a V) : Resume.PlanCost e sig (Known T) n j a V := by
  refine (path.mapState (Q := Known T) (H := Span e sig T j a) (.zero _ _) ?_).weaken (fun h => h.1)
  intro t u y obs edge s priorSpan
  have keep : ParkEndpoint a u :=
    .ofReturn (priorSpan.map fun _ _ _ _ e' p => cpu e' p) (restoreDma hb actual)
      (priorSpan.fold (fun _ z => Frame Registry.PC.ReturnJournal.kept a.cpu.external z.cpu.external)
        (.refl _) fun _ _ _ _ prev _ p => prev.trans (rf.keeps hb.1 p))
  refine ⟨⟨s,?_⟩,priorSpan.snoc edge s⟩
  rcases rf.split hb.1 s with k | m
  · exact .inl k
  · exact .inr ⟨ready.after keep,m⟩

theorem _root_.Kernel.Proofs.Direct.Assembly.Slice.LaterUser.serviceAway {t : Nat} {y : PlatformState} (later : LaterUser w e sig b t y v)
    (blocked : ProcessRun.field y 0 ProcessRun.lm.procStateOff = 2) (_ : y.cpu.CPL = 3) :
    ¬ Transport.active y 0 := by
  intro active
  obtain rfl := Option.some.inj (later.user.cpu.ready.slot.active.symm.trans active)
  exact absurd (later.user.runnable.symm.trans blocked) (by decide)

theorem savedKernelKeeps {i : Fin 16} {fw : Addr} :
    ReturnFacts w (ReturnLog.Saved Registry.PC.ReturnJournal.Extra w e sig i fw) where
  keeps hw s := s.keeps hw
  split hw s := by
    rcases (RankedTick.saved s.narrow).classify with k | last
    · exact .inl k
    · exact .inr (last.stable.mono fun _ hp => Inputs.stable hw hp)

end Kernel.Proofs.Direct.RunGuardCold
