import Kernel.Proofs.AssemblyQueueRow
import Kernel.Proofs.VisitFcntlKeep
import Kernel.Proofs.AssemblyVisitLseek

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit.FcntlRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem fcntlQueue : QueueRow (fun r _ _ _ => r = 29) AnswerStop := by
  intro w e sig b j i n ip entry call ok src
  have visit : PhysicalEntry VisitInvariant w e sig b j i := entry.backedVisit.forgetBacking
  have hb := visit.here.boot
  have hr : (regRax (traceWith e sig b j).cpu).toNat = 29 := ok
  have nr : regRax (traceWith e sig b j).cpu = 29 := BitVec.eq_of_toNat_eq (by simpa using hr)
  obtain ⟨m,pos,path⟩ := fcntlTypedKeep visit call nr
  have phys := ordinaryCallPlan visit (debugProtection hb) path fun s => s
  refine ⟨m,pos,phys.history.weaken ?_⟩
  rintro l d ⟨span,_,⟨r,post,res,roles,held⟩,frK⟩
  have chk := (visit.log.user visit.src.user.cpu.ready.slot.user.cpl).1
  have pk : RunGuardCold.Altered.Pick w e sig b j n i ip r 1 l d :=
    ⟨visit.here,visit.src,chk,call,post⟩
  have priv := post.answer.selected.ready.core.priv
  have run : SlotModel.Schedule.stateWord d.cpu.external i = 1 :=
    (ProcessRun.field_load d i (off := 688) (by decide)).trans (congrArg UInt32.toBitVec post.runnable)
  have keep : Frame (RunGuardCold.Fresh.FreshKeepW i) (traceWith e sig b j).cpu.external
      d.cpu.external :=
    frK.mono fun _ hp => SlotModel.FsRun.Fcntl.Quiet.VisitBody.keepOutside hp
  obtain ⟨k,a,pre,_,body⟩ := post.route
  have quiet : Span e sig (RunService.GuardedCpu w e sig) (j+1) (traceWith e sig b (j+1)) l d :=
    (pre.map (Q := RunService.GuardedCpu w e sig) fun _ _ _ _ _ s => s.guarded hb.1).trans
      (body.map fun _ _ _ _ _ s => s.guarded hb.1)
  exact ⟨⟨r,pk.ready (by decide) res⟩,
    transferHeld visit.src (by rw [nr]; decide) (visit.cut span).actual priv roles held,
    entry.freshLocal span priv run keep
      (frK.mono fun _ hp => SlotModel.FsRun.Fcntl.Quiet.VisitBody.filterOutside hp),
    QueueCut.fresh src entry quiet (fun s => s.toQuietCpu) keep⟩

end Kernel.Proofs.Direct.NetRun.DenialVisit.FcntlRow
