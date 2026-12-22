import Kernel.Proofs.FamilyVectorsPollService
import Kernel.Proofs.FamilyVectorsPollRetrySlot
import Kernel.Proofs.SysTransitionSlotEdgeGuard
import Kernel.Proofs.SysTransitionSlotReplayPath

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (PassiveAccess VisitInvariant)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c y : PlatformState} {k j t first n : Nat} {o : StepObs}
  {u : Option (Fin 16)} {ret : Addr} {idle flag : Bool} {x : PlatformState}
  {J : Addr → UInt8 → Prop}

theorem pollBackedS (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a)
    (path : Span e sig (PollTickS w e sig b J) j a t y) :
    CoveredPrefix e sig b t ∧ traceWith e sig b t = y ∧ UserRun.TrapBacked y.cpu.external := by
  refine path.fold (fun q z => CoveredPrefix e sig b q ∧ traceWith e sig b q = z ∧
      UserRun.TrapBacked z.cpu.external)
    ⟨h.facts.covered,h.facts.actual,h.facts.back⟩ ?_
  rintro q v z obs ⟨old,atV,back⟩ edge tick
  obtain ⟨next,atZ,_⟩ := edge.actual atV old
  refine ⟨next,atZ,?_⟩
  rcases tick.2 with c1 | ⟨s,_,_,_⟩
  · exact TrapSecure.trapBacked (CodeCheck.control c1).1 back
  · exact fun p hp => s.backing edge p (back p hp)

theorem PollTickS.access (hb : Booted pin w e b)
    (edge : Edge e sig t (traceWith e sig b t) (traceWith e sig b (t+1)) (obsWith e sig b t))
    (hit : PollTickS w e sig b J t (traceWith e sig b t) (traceWith e sig b (t+1)) (obsWith e sig b t))
    (back : UserRun.TrapBacked (traceWith e sig b t).cpu.external) :
    PassiveAccess e sig b t := by
  rcases hit.2 with c1 | ⟨s,_,_,_⟩
  · exact edgeAccess (CodeCheck.control c1).1.priv.1
      (SlotEdge.protected hb rfl edge (CodeCheck.slotEdge c1) trivial back)
  · exact phaseAccess hb edge s

end Kernel.Proofs.Direct.SlotModel.SysTransition
