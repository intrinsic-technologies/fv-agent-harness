import Kernel.Proofs.VisitGetcwdQueueQuiet
import Kernel.Proofs.AssemblyQueueRow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VisitGetcwd
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh
open Kernel.Proofs.Direct.NetRun.DenialVisit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

theorem getcwdQueue :
    QueueRow (fun r _ _ _ => r = 17) Assembly.Slice.AnswerStop := by
  intro w e sig b j i n ip original call ok queue
  have entry := original.backedVisit.forgetBacking
  have nr : regRax (traceWith e sig b j).cpu = 17 := BitVec.eq_of_toNat_eq (by simpa using ok)
  obtain ⟨c0,head⟩ := VisitRead.entryPlan entry call (cost := 185) (fun o => Framed.routedGetcwd o nr)
  refine PhysicalPlan.after ⟨c0+185,by omega,head.history⟩ ?_
  rintro l h ⟨span,long,_,hm,k,a,pre,ent,hist,_,rd,kc,kp,dk,x,y,fresh,hd,mt⟩
  have hd17 : SysTransition.Handler y 17 0x200cae x := by
    rw [nr] at hd
    exact hd
  obtain ⟨m,path⟩ := bodyFilter entry.src call pre ent hist rd kc kp hm fresh hd17 mt
  obtain ⟨dev,reg⟩ := VisitRead.handlerDevice entry call pre ent hist fresh hd mt
  have front := VisitWrite.dispatchFilter ent fresh hd17 mt
  have seen := entry.src.user.cpu.ready.slot.user.cpl
  have chk := (entry.log.user seen).1
  have suffix : Resume.PlanCost e sig (BodyTick w e sig b i) (m+14) l h (fun t d =>
      ∃ r, Pick w e sig b j n i ip r (c0+185+m) t d ∧ Assembly.Slice.UserResources w d ∧
        Frame (FreshKeep i) (traceWith e sig b j).cpu.external d.cpu.external ∧
        Frame (Window 0x62a9c0 22) (traceWith e sig b j).cpu.external d.cpu.external) := by
    refine path.history.bind ?_
    rintro t c ⟨_,elapsed,⟨en,value⟩,config⟩
    have rp := finishAt entry.src call pre ent hist rd kp dk fresh hd mt en
    have ans := VisitWrite.answerFilter (cost := c0+185+m) call.env entry.here entry.src chk call rp
      (by omega) value.nonblocking
    refine (ans.map (Q := BodyTick w e sig b i) fun _ _ _ _ _ s => .inl s).weaken ?_
    rintro u d ⟨pick,res,fr,reply⟩
    exact ⟨_,pick,res,fr,(front.trans config).trans reply⟩
  have phys := physical (entry.cut span) seen dev reg suffix.history
  refine ⟨m+14,by omega,phys.history.weaken ?_⟩
  rintro t d ⟨tail,_,typed,_,r,pick,res,fr,config⟩
  have quiet := quietSpan entry.here.boot.1 pre hist typed
  have kept : Frame (FreshKeepW i) (traceWith e sig b j).cpu.external d.cpu.external :=
    fr.mono fun _ hp => hp.1
  have priv := pick.post.answer.selected.ready.core.priv
  have run : SlotModel.Schedule.stateWord d.cpu.external i = 1 :=
    (Direct.ProcessRun.field_load d i (off := 688) (by decide)).trans
      (congrArg UInt32.toBitVec pick.post.runnable)
  exact ⟨⟨r,pick.ready (by omega) res⟩,
    transferHeld entry.src (by rw [nr]; decide) (entry.cut (span.trans tail)).actual
      priv ((FreshKeep.guards fr).mono fun _ hp => .inr hp)
      (fun _ ne => FreshKeep.held fr ne),
    original.freshLocal (span.trans tail) priv run kept config,
    queue.fresh original quiet (fun s => s) kept⟩

end Kernel.Proofs.Direct.SlotModel.VisitGetcwd
