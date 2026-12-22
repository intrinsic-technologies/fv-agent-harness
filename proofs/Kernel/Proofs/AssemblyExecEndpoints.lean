import Kernel.Proofs.AssemblyExecCommon

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.NetRun.DenialVisit (PhysicalEntry)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry ScheduledAnswer)
open Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre (ExecSpan)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b a d : PlatformState}
  {k n k' l : Nat} {i : Fin 16} {ip v : Addr}

theorem mixedCommitInput {H : Direct.Invariant} (entry : PhysicalEntry H w e sig b k i)
    (call : IssuedCall w e sig b k i n ip)
    (pre : Span e sig (PidStep w e sig) (k+1) (traceWith e sig b (k+1)) k' a)
    (ent : AtDispatchEntry w e sig b k i ip k' a)
    (path : ExecSpan w e sig b k' a l d) (sel : Selected w e i d)
    (fr : Frame (fun q => Inputs q ∧ ExecPre.outsidePre i q)
      (traceWith e sig b k).cpu.external d.cpu.external)
    (long : k+1+1 ≤ l) (ready : ∃ rs m, ExecPre.Ready i rs m (view d))
    (nr : (regRax (traceWith e sig b k).cpu).toNat = 23) :
    CommitInput w e sig b k i ip l d := by
  have ctx := execContext entry call pre ent path sel fr
  obtain ⟨cov,eq,_⟩ := path.fresh.traced ent.state ent.covered
  obtain ⟨guard,others⟩ := CommitInput.frames fr
  have privileged := BlockFrame.KernelSpan.span ent.state ent.covered path.fresh
    (fun hit => (hit.park entry.here.boot.1).1.1.kernel)
  have caller := BlockFrame.Mutator.pid call pre (by
    change (regRax (traceWith e sig b k).cpu).toNat ∈ _
    rw [nr]
    decide)
  have le := FaultDispatch.RolesCut.span_le path.fresh
  exact ⟨⟨k',a,ent⟩,⟨k+1,_,1,entry.here,by decide,ctx.ticks,long⟩,
    ⟨k,by omega,entry.src.user.cpu.ready.slot.user.cpl⟩,cov,eq,ready,sel,
    path.data.ordinary ent.data,path.conditions ent.conditions sel,ctx.common,
    ctx.registered,ctx.resources,ctx.peers,guard,others,caller.extend le privileged,
    fun f hist => by
      apply hist k (by omega) call.start.origin.entered
      unfold ProcessDescriptors.Rebinds
      rw [show (traceWith e sig b k).cpu.GPR[0].toNat = 23 from nr]
      trivial⟩

theorem mixedAnswerReady {H : Direct.Invariant} (entry : PhysicalEntry H w e sig b k i)
    (call : IssuedCall w e sig b k i n ip)
    (pre : Span e sig (PidStep w e sig) (k+1) (traceWith e sig b (k+1)) k' a)
    (ent : AtDispatchEntry w e sig b k i ip k' a)
    (path : ExecSpan w e sig b k' a l d)
    (sa : ScheduledAnswer w e (traceWith e sig b) k i v d)
    (fr : Frame (fun q => Inputs q ∧ ExecPre.outsidePre i q)
      (traceWith e sig b k).cpu.external d.cpu.external)
    (long : k+1+1 ≤ l) :
    RunGuardCold.AnswerReady w e sig b (Assembly.Slice.UserResources w) i v l d := by
  have ctx := execContext entry call pre ent path sa.selected fr
  refine ⟨⟨k+1,_,1,entry.here,by decide,ctx.ticks,long⟩,
    ⟨k,by omega,entry.src.user.cpu.ready.slot.user.cpl⟩,sa.answer.toAtSchedule,
    ⟨_,sa.answer.words⟩,?_,?_,sa.selected,sa.data,path.conditions ent.conditions sa.selected,
    ctx.common,ctx.registered,ctx.peers,ctx.resources⟩
  · have cur := (SysTransition.same_current sa.answer.guards).trans ent.origin.current
    rw [Schedule.current,SysTransition.current_load]
    exact (congrArg UInt32.toBitVec cur).trans ((by decide +kernel : ∀ u : Fin 16,
      u.val.toUInt32.toBitVec = (SysTransition.slotNum u).setWidth 32) i)
  · exact (Direct.ProcessRun.field_load d i (off := 688) (by decide)).trans
      (congrArg UInt32.toBitVec ((sa.state i).trans ent.origin.runnable))

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
