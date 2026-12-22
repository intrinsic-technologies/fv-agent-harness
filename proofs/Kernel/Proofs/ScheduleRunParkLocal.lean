import Kernel.Proofs.AssemblyServiceCut
import Kernel.Proofs.RunGuardPhysicalReturnVisit
import Kernel.Proofs.ScheduleRunParkInstallEndpoint
import Kernel.Proofs.ScheduleRunParkService

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (ServiceCut ServiceParent ServiceWait VisitInvariant AtCut PhysicalTick PhysicalPlan)
open SlotModel.Schedule (roundSlot stateWord)
open SlotModel.SysTransition (procWord SavedFrame)
open ProcessRun (field field_load lm RoleBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 490000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y a z : PlatformState} {u dest : Option (Fin 16)} {ret nr : Addr}
  {start k j l m first n : Nat} {idle flag : Bool} {v : Fin 16} {V : Resume.Post}

def ParkLocal (s : TraceStates) (k : Nat) (x : PlatformState) : Prop :=
  ServiceCut s k ∧ RankedVisitInputs x

omit [Kernel.Proofs.NetworkConfig] in
theorem ParkSlot.service (slot : ParkSlot 0 x y) (wait : field y 0 lm.procStateOff = 2) :
    field x 0 lm.procStateOff = 2 ∧ Frame (SavedFrame 0) x.cpu.external y.cpu.external := by
  refine ⟨UInt32.toBitVec_inj.mp ?_,slot.saved⟩
  exact (field_load x 0 (off := 688) (by decide)).symm.trans (slot.state.symm.trans
    ((field_load y 0 (off := 688) (by decide)).trans (congrArg UInt32.toBitVec wait)))

theorem ParkLocal.frame (prior : ParkLocal (traceWith e sig b) k x)
    (cut : AtCut VisitInvariant w e sig b start k x)
    (path : Span e sig (PhysicalTick VisitInvariant w e sig b) k x l y)
    (priv : y.cpu.CPL = 0) (ep : ParkEndpoint x y) (slot : ParkSlot 0 x y)
    (roles : Frame RoleBytes x.cpu.external y.cpu.external) :
    ParkLocal (traceWith e sig b) l y := by
  obtain ⟨_,atY,_⟩ := path.traced cut.actual cut.covered
  refine ⟨⟨prior.1.wait.kernel cut.covered cut.actual path priv slot.service,?_⟩,
    prior.2.after ep⟩
  have parent := prior.1.parent
  rw [cut.actual] at parent
  rw [atY]
  exact parent.frame roles

theorem ParkLocal.scan (prior : ParkLocal (traceWith e sig b) k x)
    (cut : AtCut VisitInvariant w e sig b start k x)
    (path : Span e sig (PhysicalTick VisitInvariant w e sig b) k x l y)
    (ready : SlotModel.Ready w e x)
    (log : Span e sig (ParkScanTick w e sig dest) k x l y) :
    ParkLocal (traceWith e sig b) l y := by
  obtain ⟨ep,slots⟩ := ParkEndpoint.scan cut.boot.1 ready.dma log
  refine prior.frame cut path ?_ ep (slots 0) ?_
  · exact log.fold (fun _ c => c.cpu.CPL = 0) ready.core.priv
      fun _ _ _ _ _ _ s => s.root.1.1.1.priv.2
  exact log.fold (fun _ c => Frame RoleBytes x.cpu.external c.cpu.external) (.refl _)
    fun _ _ _ _ old _ s => old.trans ((s.frame cut.boot.1).mono fun _ hp => .inl (.inl hp))

theorem ParkLocal.scanPlan (prior : ParkLocal (traceWith e sig b) k x)
    (cut : AtCut VisitInvariant w e sig b start k x)
    (src : ParkFacts w e sig b u ret flag k x)
    (path : Resume.PlanCost e sig (ParkScanTick w e sig dest) m k x V) :
    Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) m k x
      (fun l y => V l y ∧ ParkLocal (traceWith e sig b) l y) := by
  have plan := parkVisitCarry.scanPlan cut src.seen src.common.device src.registered path.history
  refine plan.history.weaken ?_
  rintro _ _ ⟨actual,_,journal,_,out⟩
  exact ⟨out,prior.scan cut actual src.ready journal⟩

theorem ParkLocal.dispatch (prior : ParkLocal (traceWith e sig b) k x)
    (cut : AtCut VisitInvariant w e sig b start k x)
    (path : Span e sig (PhysicalTick VisitInvariant w e sig b) k x j a)
    (h : ParkHandler w e sig b u ret idle first n flag k x j a) :
    ParkLocal (traceWith e sig b) j a := by
  have cpu := h.dispatch.map (Q := RunService.GuardedCpu w e sig)
    fun _ _ _ _ _ step => (parkScanChecks (b := b) cut.boot.1 (parkDispatchRoot step)).2
  have fr : Frame ScanLog.kept x.cpu.external a.cpu.external := by
    apply h.outside.mono
    intro p hp
    apply ParkOutside.dispatch idle
    refine ⟨ScanLog.input hp,?_⟩
    have hi : p.toNat < 0x62a9f0 := by
      rcases hp with (role|files) | range
      · have := Registry.role_below role
        omega
      · have := Registry.file_bounds files
        omega
      exact range.2
    unfold Window
    omega
  obtain ⟨ep,slots⟩ := ParkEndpoint.ofScan cpu h.entry.facts.ready.dma fr
  exact prior.frame cut path h.facts.ready.core.priv ep (slots 0) (fr.mono fun _ hp => .inl (.inl hp))

theorem ParkReturn.serviceFrame
    (out : ParkReturn w e sig b u ret idle flag nr j a m l y)
    (blocked : field y 0 lm.procStateOff = 2) :
    field a 0 lm.procStateOff = 2 ∧ Frame (SavedFrame 0) a.cpu.external y.cpu.external := by
  have wait : stateWord y.cpu.external 0 = 2 :=
    (field_load y 0 (off := 688) (by decide)).trans (congrArg UInt32.toBitVec blocked)
  rcases out.state 0 with same | ⟨_,_,free⟩
  · have entry : field a 0 lm.procStateOff = 2 :=
      UInt32.toBitVec_inj.mp ((field_load a 0 (off := 688) (by decide)).symm.trans
        (same.symm.trans wait))
    exact ⟨entry,(ParkSlot.held (x := a) (y := y) (out.preserved 0 (.inr entry)).held).saved⟩
  exact absurd (wait.symm.trans free) (by decide)

theorem ParkLocal.returned (prior : ParkLocal (traceWith e sig b) j a)
    (cut : AtCut VisitInvariant w e sig b start j a)
    (path : Span e sig (PhysicalTick VisitInvariant w e sig b) j a l y)
    (out : ParkReturn w e sig b u ret idle flag nr j a m l y)
    (parent : ServiceParent y.cpu.external) (ready : RankedVisitInputs y) :
    ParkLocal (traceWith e sig b) l y := by
  refine ⟨⟨prior.1.wait.kernel cut.covered cut.actual path out.facts.ready.core.priv
    out.serviceFrame,?_⟩,ready⟩
  rw [out.facts.actual]
  exact parent

end Kernel.Proofs.Direct.RunGuardCold
