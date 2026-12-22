import Kernel.Proofs.UserFaultSurvivorSaved
import Kernel.Proofs.FlowCertAssemblyResourceVisit
import Kernel.Proofs.DwordCompareWriteSwitch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.Schedule (modeAddr)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtBadExit CanResume FastResult procWord badExitCost)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 330000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k l : Nat}
  {b x f : PlatformState} {v : Fin 16} {ret : Addr}

section Projections
variable {j : Nat} {a c : PlatformState} {o : StepObs} {fw : Addr}

theorem SavedStep.guarded (hw : valid w) (h : SavedStep w e sig v fw j a c o) :
    RunService.GuardedCpu w e sig j a c o := by
  rcases h with r | s | x
  · exact ⟨RunService.QuietCpu.trap r.1.1.1,EgressRun.NicFrame.trap hw r.1.1.1,r.1.1.1.replays,
      r.1.2.2.skip.flag⟩
  · obtain ⟨step,_,_,_⟩ := s
    have log := step.replays
    cases step with
    | pause p =>
      exact ⟨.trapExit (i := v) (f := fw) (.inr (.pause p)),EgressRun.NicFrame.trap hw (.inl p),log,
        p.beforeStore.skip.flag⟩
    | sysret pre q =>
      refine ⟨.trapExit (i := v) (f := fw) (.inr (.sysret pre q)),.empty log q.bus.stores,log,fun u v hit => ?_⟩
      rw [q.bus.stores] at hit
      cases hit
  · exact x.guarded hw

theorem SavedStep.kept (h : SavedStep w e sig v fw j a c o) :
    Frame Registry.PC.Journal.kept a.cpu.external c.cpu.external ∧ Registry.PC.skip a := by
  rcases h with r | s | x
  · exact ⟨r.1.2.1,r.2⟩
  · exact ⟨s.kept,s.skip⟩
  · exact ⟨fun p hp => Or.elim hp (fun r => x.1.2.roles p r) (fun f => x.1.2.files p f),x.2⟩

theorem SavedStep.tables (h : SavedStep w e sig v fw j a c o) : UserRun.TableFrame a c := by
  rcases h with r | s | x
  · exact r.1.1.1.descriptors
  · exact SlotModel.SysTransition.TrapExitStep.descriptors (.inr s.step)
  · exact x.1.1.descriptors

theorem SavedStep.edge (h : SavedStep w e sig v fw j a c o) : RunEdge w e sig j a c o :=
  (h.checked a).1.step

theorem SavedStep.resourceStep (hw : valid w)
    (old : SlotModel.DwordCompare.Write.Resources a.cpu.external) (edge : Edge e sig j a c o)
    (h : SavedStep w e sig v fw j a c o) : SlotModel.DwordCompare.Write.Resources c.cpu.external := by
  rcases h with r | s | x
  · exact old.trapSwitchSpan (root := none) hw (.snoc (.zero _ _) edge (.inl r.1.1.1))
  · obtain ⟨step,_,_,_⟩ := s
    cases step with
    | pause p => exact old.trapSwitchSpan (root := none) hw (.snoc (.zero _ _) edge (.inl (.inl p)))
    | sysret pre q =>
      have st : Frame (Resume.StableByte w) (raiseSignal (sig j) a).cpu.external _ :=
        q.serviced.frame.mono fun _ hp => hp.2
      rw [(raised_fields (sig j) a).2.2.2.2.1] at st
      exact old.nic hw (st.mono fun _ hp => hp.1)
  · exact old.sysret hw (.snoc (.zero _ _) edge x.1.1)

end Projections

theorem SavedStep.resources {fw : Addr} {m : Nat} {g : PlatformState} (hw : valid w)
    (h : SlotModel.DwordCompare.Write.Resources f.cpu.external)
    (dma : FlowCert.DmaBacked f.cpu.external)
    (path : Span e sig (SavedStep w e sig v fw) l f m g) :
    SlotModel.DwordCompare.Write.Resources g.cpu.external ∧ FlowCert.DmaBacked g.cpu.external :=
  path.fold (fun _ z => SlotModel.DwordCompare.Write.Resources z.cpu.external ∧
      FlowCert.DmaBacked z.cpu.external) ⟨h,dma⟩
    fun _ _ _ _ old edge step => ⟨SavedStep.resourceStep hw old.1 edge step,
      RunService.replay_aperture edge (step.guarded hw).log old.2⟩

theorem SavedStep.userResources {fw : Addr} {m : Nat} {g base : PlatformState}
    (h : Assembly.Slice.UserResources w f) (hb : Booted pin w e base)
    (path : Span e sig (SavedStep w e sig v fw) l f m g)
    (out : FastResult w f v ret (view f) g) : Assembly.Slice.UserResources w g := by
  obtain ⟨_,copy,fr⟩ := out.copied hb.1
  exact h.keep (h.tables.resumed hb.1 out).1 (SavedStep.resources hb.1 h.io h.dma path)
    ((copy.frame.mono fun _ hp => hp.restore v).trans (fr.mono fun _ hp => hp.records.input))

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
