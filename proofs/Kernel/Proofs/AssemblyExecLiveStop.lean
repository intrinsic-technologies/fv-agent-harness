import Kernel.Proofs.AssemblyExecInputVisit
import Kernel.Proofs.AssemblyExecExitPark
import Kernel.Proofs.AssemblyExecLoadBranch
import Kernel.Proofs.FamilyExecQueuePark
import Kernel.Proofs.FamilyExecQueueExitWords
import Kernel.Proofs.AssemblyLiveReplay

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Assembly.Slice (StrongTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d f : PlatformState} {k j t n l : Nat} {i : Fin 16} {ip : Addr} {o : StepObs}
open Direct.ProcessRun (RoleBytes field_load)
open SlotModel.Schedule (stateWord)
open Assembly.Slice (ExecStop)

def ExecLiveResult (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (i : Fin 16) : Resume.Post := fun l f =>
  ExecStop w e sig b k i l f ∧ Transfer (traceWith e sig b) k l ∧
    RunGuardCold.ParkLocal (traceWith e sig b) l f ∧ LiveQueueCut e sig b l f

structure ExecProgress (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (i : Fin 16) (l : Nat) (f : PlatformState) : Prop where
  physical : Span e sig (PhysicalTick VisitInvariant w e sig b) (k+1) (traceWith e sig b (k+1)) l f
  guarded : Span e sig (RunService.GuardedCpu w e sig) (k+1) (traceWith e sig b (k+1)) l f
  roles : Frame RoleBytes (traceWith e sig b k).cpu.external f.cpu.external
  fds : ∀ v, v ≠ i → Frame (fdBytes v) (traceWith e sig b k).cpu.external f.cpu.external
  queue : Frame ExecLoadQueueBytes (traceWith e sig b k).cpu.external f.cpu.external

theorem ExecProgress.body {Q : Resume.Post}
    (p : ExecProgress w e sig b k i j a)
    (entry : PhysicalEntry ServiceVisits w e sig b k i) (other : i ≠ 0)
    (plan : Resume.PlanCost e sig (ExecBodyStep w e sig b i) n j a
      (fun t d => Q t d ∧ Frame ExecLoadQueueBytes a.cpu.external d.cpu.external)) :
    Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) n j a
      (fun l f => Q l f ∧ ExecProgress w e sig b k i l f) := by
  have at0 := entry.backedVisit.forgetBacking.cut p.physical
  have lifted := ExecBodyStep.physical at0 ⟨k,at0.order,entry.src.user.cpu.ready.slot.user.cpl⟩
    (ExecPre.execOrigin entry p.guarded) other plan
  apply lifted.history.weaken
  rintro l f ⟨path,_,⟨out,frame⟩,roles,fds,guarded,_⟩
  exact ⟨out,p.physical.trans path,p.guarded.trans guarded,p.roles.trans roles,
    fun v ne => (p.fds v ne).trans (fds v),p.queue.trans frame⟩

theorem ExecProgress.park (p : ExecProgress w e sig b k i l f)
    (entry : PhysicalEntry ServiceVisits w e sig b k i)
    (priv : f.cpu.CPL = 0) (run : stateWord f.cpu.external i = 1)
    (peers : ExecSurvivors i (traceWith e sig b k).cpu.external f.cpu.external) :
    RunGuardCold.ParkLocal (traceWith e sig b) l f :=
  execPark entry p.physical priv run p.roles peers p.fds
    (p.queue.mono fun _ hp => .inl hp) p.guarded

theorem ExecFreshVisit.stopQ (v : ExecFreshVisit w e sig b k i l f)
    (entry : PhysicalEntry ServiceVisits w e sig b k i)
    (nr : (regRax (traceWith e sig b k).cpu).toNat = 23)
    (src : LiveQueueCut e sig b k (traceWith e sig b k))
    (cut : CommitInput w e sig b k i ip j a) (p : ExecProgress w e sig b k i l f) :
    ExecLiveResult w e sig b k i l f := by
  have at0 := entry.backedVisit.forgetBacking.cut p.physical
  exact ⟨.inr (.inl v.toExecFreshReady),cut.transfer nr at0.actual (.inl v) v.liveKept,
    p.park entry v.selected.ready.core.priv v.runnable v.survivors,
    execLiveQueue entry p.guarded src p.queue⟩

theorem ExecFailed.stopQ (v : ExecFailed w e sig b i j a l f)
    (entry : PhysicalEntry ServiceVisits w e sig b k i)
    (nr : (regRax (traceWith e sig b k).cpu).toNat = 23)
    (src : LiveQueueCut e sig b k (traceWith e sig b k))
    (cut : CommitInput w e sig b k i ip j a) (words : ExecReplyWords i a.cpu.external)
    (p : ExecProgress w e sig b k i l f) :
    PhysicalPlan VisitInvariant w e sig b (ExecLiveResult w e sig b k i) l f := by
  have at0 := entry.backedVisit.forgetBacking.cut p.physical
  have run : stateWord f.cpu.external i = 1 :=
    (field_load f i (off := 688) (by decide)).trans (congrArg UInt32.toBitVec (v.runnableFrom cut))
  have park := p.park entry v.selected.ready.core.priv run
    (cut.survivors.trans (ExecSurvivors.ofHeader v.header))
  obtain ⟨cost,pos,rest⟩ := v.exitPark cut words at0 (ExecPre.execOrigin entry p.guarded) park
  refine ⟨cost,pos,rest.history.weaken ?_⟩
  rintro t d ⟨path,_,exit,live,localPark,guarded,_,_,orphan,back⟩
  have endCut := entry.backedVisit.forgetBacking.cut (p.physical.trans path)
  exact ⟨.inr (.inr exit),cut.transfer nr endCut.actual (.inr exit) live,localPark,
    execLiveQueue entry (p.guarded.trans guarded) src
      ((p.queue.trans orphan.queueFrame).trans back.queueFrame)⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
