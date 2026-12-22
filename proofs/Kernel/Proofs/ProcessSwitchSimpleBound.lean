import Kernel.Proofs.ProcessSwitchImageSimple
import Kernel.Proofs.BlockedOriginBeforeSpec
import Kernel.Proofs.BlockedOriginOther

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall PidStep OutsideCall)
open RunGuardCold (AnswerReady)
open RunGuardCold.Fresh (FreshKeepW)
open Assembly.Slice (UserResources Refused)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 620000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j k l m n cost : Nat} {i : Fin 16} {ip r : Addr}

open PipeRetry (BeforeBound OrdinaryKeeps OtherCut OtherCalls Bound)

theorem framedBound (before : BeforeBound) (keep : OrdinaryKeeps)
    (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (pos : 0 < cost)
    (plan : Resume.PlanCost e sig (SlotModel.SysTransition.Driver.Framed.Prefix w e sig) cost
      (j+1) (traceWith e sig b (j+1)) (fun t d =>
        Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) t d ∧
        j+1+cost ≤ t ∧ ∃ k a,
          SlotModel.SysTransition.History.Scheduled w e sig b j i ip k a m r t d))
    (lt : j < l) (bound : Bound e sig b l) : OtherCut w e sig b i j l := by
  obtain ⟨t,d,jt,tl,_,_,quiet,path,lo,k,a,out⟩ :=
    before bound entry.here.boot plan
      (fun _ _ hit => keep (b := b) entry.here.boot.1 (.inl hit)) rfl entry.here.covered lt
  have p := entry.here
  have src := entry.src
  have chk := (entry.log.user src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨svc,tables,roles,ch,files,bal,ends,_⟩ :=
    SlotModel.ProcessRun.exec_interval call p.boot src.user chk src.registered path
  have ready : AnswerReady w e sig b (UserResources w) i r t d :=
    RunGuardCold.refusedReady p src call pos
    ⟨path,lo,out.queued,out.conditions,
      ⟨roles,ch,files,bal,ends,tables,out.queued.selected.memory,svc.finish (out.queued.counters call),
        ProcessDescriptors.Fixed.pidRegistry call path src.user.system.fixed⟩,
      svc.registration,SlotModel.SysTransition.History.queuedPeer src.peers out.queued⟩
  have outer : Frame (fun q => OutsideCall i q ∧ Inputs q) (traceWith e sig b j).cpu.external
      d.cpu.external := fun q hq => (out.frame q hq).trans (out.entry.frame q hq.2)
  have fresh : Frame (FreshKeepW i) (traceWith e sig b j).cpu.external d.cpu.external :=
    outer.mono fun _ hp => ⟨hp.1.2.1,hp.1.1⟩
  refine ⟨t,d,by omega,tl,approachAnswer ready,?_,quiet⟩
  intro v blocked
  have ne : v ≠ i := by
    rintro rfl
    exact absurd (ready.runnable.symm.trans blocked.1) (by decide)
  have held := FreshKeepW.held fresh ne
  exact ⟨ne,held.mono (fun _ hp => hp.held),pidPeerReads entry ne path held⟩

theorem getpidBound (before : BeforeBound) (keep : OrdinaryKeeps) :
    OtherCalls (· = 31) := by
  intro w e sig b j i n ip l entry call nr lt _ bound
  have num : regRax (traceWith e sig b j).cpu = 31 := BitVec.eq_of_toNat_eq nr
  obtain ⟨_,sz,plan⟩ := SlotModel.SysTransition.History.framedPidAnswer call
    fun ent => SlotModel.SysTransition.History.framedAnswerPlan ent call.env
      (SlotModel.SysTransition.GetpidRow.Framed.getpidAnswer ent.origin num)
  exact framedBound before keep entry call (by omega) plan lt bound

theorem refusedBound (before : BeforeBound) (keep : OrdinaryKeeps)
    (entry : PhysicalEntry LiveQueueVisits w e sig b j i) (call : IssuedCall w e sig b j i n ip)
    (nr : Refused (regRax (traceWith e sig b j).cpu).toNat (traceWith e sig b) j)
    (lt : j < l) (bound : Bound e sig b l) : OtherCut w e sig b i j l := by
  obtain ⟨_,_,_,pos,_,plan⟩ := SlotModel.SysTransition.History.VisitRefusal.refusalPlan call nr
  exact framedBound before keep entry call pos plan lt bound

end Kernel.Proofs.Direct.ProcessSwitch
