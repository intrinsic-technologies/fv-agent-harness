import Kernel.Proofs.FamilyVectorsPollAccess
import Kernel.Proofs.FamilyVectorsPollServiceRetry
import Kernel.Proofs.SysTransitionReadSlot0Access
import Kernel.Proofs.ScheduleRunParkService

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (PassiveBytes PassiveAccess PhysicalTick VisitInvariant
  passivePlanKeep)
open Kernel.Proofs.Direct.NetRun.DeferredTx (Retained)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c y : PlatformState} {k j t first n : Nat} {o : StepObs} {V : Resume.Post} {T : Check}
  {u : Option (Fin 16)} {ret : Addr} {idle flag : Bool} {x : PlatformState}
  {J : Addr → UInt8 → Prop}

theorem pollServiceKeep_phys0 {p : Addr} (h : PhysKeep0 p) : PollServiceKeep p := by
  rcases h with phys | sf
  · rcases phys with park | pass
    · exact .inl park
    · exact .inr (.inl pass)
  · exact .inr (.inr sf)

variable [Kernel.Proofs.NetworkConfig]

theorem codeZ_frames (hw : valid w) (step : HighCert.TrapSecure (fun _ => False) J w e sig k a c o)
    (avoid : StoresAvoid PollServiceKeep e sig k a) :
    Frame ProcessRun.RoleBytes a.cpu.external c.cpu.external ∧
      Frame (SavedFrame 0) a.cpu.external c.cpu.external :=
  ⟨(PipeEffects.frame hw step (fun q v mem hq => avoid q v mem (.inr (.inl hq)))).mono
      fun _ hq => .inl (.inr hq),
    trapSavedFrame step hw fun q v mem hq => avoid q v mem (pollServiceKeep_phys0 hq)⟩

theorem pollSlot0Blocked (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a)
    (blocked : Transport.blockedRetry FsRun.lm pin (traceWith e sig b) j)
    (path : Span e sig (PollTickXZ w e sig b J) j a t y) :
    CoveredPrefix e sig b t ∧ traceWith e sig b t = y ∧
      Transport.blockedRetry FsRun.lm pin (traceWith e sig b) t := by
  have hw := h.facts.boot.1
  refine path.fold (fun q z => CoveredPrefix e sig b q ∧ traceWith e sig b q = z ∧
      Transport.blockedRetry FsRun.lm pin (traceWith e sig b) q)
    ⟨h.facts.covered,h.facts.actual,blocked⟩ ?_
  rintro q v z obs ⟨old,atV,hit⟩ edge tick
  obtain ⟨next,atZ,atObs⟩ := edge.actual atV old
  subst atV atZ atObs
  refine ⟨next,rfl,?_⟩
  rcases tick.2 with c1 | c2 | ⟨s,_,_,_⟩
  · have step := (CodeCheck.control c1).1
    have fr := codeZ_frames hw step (CodeCheck.check c1).1.1.1
    exact blockedNext hit fr.1 fr.2 step.kept.root step.priv.2
  · have step := (CodeCheck.control c2).1
    have fr := codeZ_frames hw step (CodeCheck.check c2).1.1
    exact blockedNext hit fr.1 fr.2 step.kept.root step.priv.2
  · exact phaseBlocked hw s hit

theorem pollPhysicalPlan (hb : Booted pin w e b) (cv : CoveredPrefix e sig b j)
    (dev : Kernel.Proofs.Direct.Assembly.Device w e sig b j (traceWith e sig b j))
    (reg : Kernel.Proofs.Direct.RunService.Registration e sig b j (traceWith e sig b j))
    (ledger : Kernel.Proofs.Direct.NetRun.Ledger w e sig b j)
    (cal : Kernel.Proofs.Direct.NetRun.Calibrated e sig b j (traceWith e sig b j))
    (held : Retained w (traceWith e sig b) (obsWith e sig b) j)
    (path : Resume.PlanCost e sig T n j (traceWith e sig b j) V)
    (proj : ∀ {t a c o}, T t a c o → PollTickX w e sig b J t a c o)
    (nic : ∀ p v, J p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p)
    (access : ∀ {t}, CoveredPrefix e sig b t →
      Span e sig T j (traceWith e sig b j) t (traceWith e sig b t) →
      Edge e sig t (traceWith e sig b t) (traceWith e sig b (t+1)) (obsWith e sig b t) →
      T t (traceWith e sig b t) (traceWith e sig b (t+1)) (obsWith e sig b t) →
      PassiveAccess e sig b t) :
    Resume.PlanCost e sig (fun t a c o => PhysicalTick VisitInvariant w e sig b t a c o ∧ T t a c o)
      n j (traceWith e sig b j) V :=
  passivePlanKeep hb cv dev reg ledger cal held path
    (fun hit => ⟨(proj hit).1.strong,(proj hit).1.1.2.2.2.2.1⟩)
    (fun cov span edge hit => pollEffects hb edge (proj hit) nic (access cov span edge hit))

end Kernel.Proofs.Direct.SlotModel.SysTransition
