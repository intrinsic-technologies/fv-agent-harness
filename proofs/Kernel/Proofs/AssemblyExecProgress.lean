import Kernel.Proofs.AssemblyExecLiveStop
import Kernel.Proofs.AssemblyExecFrontPost
import Kernel.Proofs.AssemblyExecImage
import Kernel.Proofs.FamilyExecQueueImageWords
import Kernel.Proofs.FamilyExecQueueImageWordsPeer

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
open Direct.ProcessRun (RoleBytes field field_load lm role_eq)
open SlotModel.Schedule (stateWord)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtDispatchEntry)
open Assembly.Slice (AnswerStop)

theorem ExecFrontPost.refusedQ
    (h : ExecFrontPost w e sig b k i ip j a)
    (entry : PhysicalEntry ServiceVisits w e sig b k i)
    (src : LiveQueueCut e sig b k (traceWith e sig b k))
    (p : ExecProgress w e sig b k i j a)
    (answer : AnswerStop w e sig b k i j a) (tr : Transfer (traceWith e sig b) k j)
    (priv : a.cpu.CPL = 0) (ent : AtDispatchEntry w e sig b k i ip t d) :
    ExecLiveResult w e sig b k i j a := by
  have eq : field a i lm.procStateOff = field (traceWith e sig b k) i lm.procStateOff :=
    role_eq (off := lm.procStateOff) p.roles i (by decide) (by decide)
  have run : stateWord a.cpu.external i = 1 :=
    (field_load a i (off := 688) (by decide)).trans
      (congrArg UInt32.toBitVec (eq.trans ent.origin.runnable))
  exact ⟨.inl answer,tr,p.park entry priv run (CommitInput.frames h.2.1).2,
    execLiveQueue entry p.guarded src p.queue⟩

theorem CommitInput.sweepQ (cut : CommitInput w e sig b k i ip j a)
    (entry : PhysicalEntry ServiceVisits w e sig b k i) (other : i ≠ 0)
    (inode : ExecPre.InodeSource a.cpu.external n) (ordinary : n ≠ 2)
    (p : ExecProgress w e sig b k i j a) :
    Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) (execImageCost i (view a)) j a
      (fun l c => ExecImageVisit w e sig b k i j a n l c ∧ ExecProgress w e sig b k i l c) := by
  have at0 := entry.backedVisit.forgetBacking.cut p.physical
  have plan := cut.imagePhysical other inode ordinary at0 (ExecPre.execOrigin entry p.guarded)
  apply plan.history.weaken
  rintro l c ⟨phys,_,v,call,guarded,_⟩
  exact ⟨v,p.physical.trans phys,p.guarded.trans guarded,
    (v.guardsFrom cut).mono fun _ hp => .inr hp,
    fun u ne => (p.fds u ne).trans (call.peerFds u ne),p.queue.trans call.queueFrame⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
