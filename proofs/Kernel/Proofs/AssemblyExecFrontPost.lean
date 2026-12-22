import Kernel.Proofs.AssemblyExecInputVisit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre (ExecSpan PreCheckS PreResult outsidePre)
open Assembly.Slice (AnswerStop)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i : Fin 16} {j k l n : Nat} {ip : Addr}

def ExecFrontPost (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip : Addr) : Resume.Post := fun t d =>
  Span e sig (RunService.GuardedCpu w e sig) (j+1) (traceWith e sig b (j+1)) t d ∧
  Frame (fun p => Inputs p ∧ outsidePre i p) (traceWith e sig b j).cpu.external d.cpu.external ∧
  ((AnswerStop w e sig b j i t d ∧ Transfer (traceWith e sig b) j t ∧
      d.cpu.CPL = 0 ∧ ∃ k a, AtDispatchEntry w e sig b j i ip k a) ∨
    (CommitInput w e sig b j i ip t d ∧ i ≠ 0 ∧
      (∃ m, ExecPre.InodeSource d.cpu.external m ∧ m ≠ 2) ∧ ExecReplyWords i d.cpu.external))

def ExecFrontExact (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip : Addr) : Resume.Post := fun t d =>
  ExecFrontPost w e sig b j i ip t d ∧
    ((∃ r, RunGuardCold.AnswerReady w e sig b (Assembly.Slice.UserResources w) i r t d ∧
      SysTransition.ScheduledAnswer w e (traceWith e sig b) j i r d) ∨
    (CommitInput w e sig b j i ip t d ∧ i ≠ 0 ∧
      (∃ m, ExecPre.InodeSource d.cpu.external m ∧ m ≠ 2) ∧ ExecReplyWords i d.cpu.external))

theorem afterDecisionExact
    (entry : PhysicalEntry ServiceVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 23)
    (path : ExecSpan w e sig b k a l c)
    (long : j+1+1 ≤ l)
    (result : PreResult w e i a l c)
    (steps : Span e sig (PhysicalTick VisitInvariant w e sig b) (j+1) (traceWith e sig b (j+1)) l c)
    (guarded : Span e sig (RunService.GuardedCpu w e sig) (j+1) (traceWith e sig b (j+1)) l c) :
    ∃ cost, Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) cost l c
      (ExecFrontExact w e sig b j i ip) := by
  have hb := entry.here.boot
  obtain ⟨u,route,_,other,sel,_,failed|ok⟩ := result
  · obtain ⟨z,v,mt,fail,nb,kept⟩ := failed
    have tail := ExecPre.refusalPlanQ (l := l) hb.2.1 ent route fail kept nb sel
      (path.data.ordinary ent.data) mt
    have cut := entry.backedVisit.forgetBacking.cut steps
    have plan := PreCheckS.physical cut ⟨j,cut.order,entry.src.user.cpu.ready.slot.user.cpl⟩
      (ExecPre.execOrigin entry guarded) path.memory
      (tail.history.map (Q := PreCheckS i w e sig) fun _ _ _ _ _ hit => .inl (.inl hit))
    refine ⟨23,plan.weaken ?_⟩
    rintro t d ⟨⟨span,_,answer,fr,_⟩,time,_,rest⟩
    have all := path.refusal hb.1 span
    have ready := mixedAnswerReady entry call pre ent all answer fr (by omega)
    have priv := answer.selected.ready.core.priv
    exact ⟨⟨guarded.trans rest,fr,.inl ⟨⟨_,ready⟩,refusalTransfer ent nr
      (all.fresh.traced ent.state ent.covered).2.1 priv fr,priv,_,_,ent⟩⟩,
      .inl ⟨_,ready,answer⟩⟩
  · obtain ⟨ready,inode,kept⟩ := ok
    have frame := ExecPre.outsideFromStack ent route kept
    have input := mixedCommitInput entry call pre ent path sel frame long ⟨_,_,ready⟩ nr
    have reply := ExecPre.commitReplyWords ent route kept
    have words := input.replyWords reply
    exact ⟨0,.here ⟨⟨guarded,frame,.inr ⟨input,other,inode,words⟩⟩,
      .inr ⟨input,other,inode,words⟩⟩⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
