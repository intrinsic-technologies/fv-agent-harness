import Kernel.Proofs.FamilyExecCommitDeniedLocal
import Kernel.Proofs.AssemblyQueueRow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly.Slice (ExecClosed AnswerStop)
open Kernel.Proofs.Direct.SlotModel.ProcessRun (execDeniedTyped role_exec)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

theorem execDeniedQueue :
    QueueRow (fun r i s k => r = 23 ∧ ExecClosed i s k) AnswerStop := by
  intro w e sig b k i n ip entry call ok queue
  obtain ⟨nr0,closed⟩ := ok
  have nr : regRax (traceWith e sig b k).cpu = 23 := BitVec.eq_of_toNat_eq (by rw [nr0]; rfl)
  obtain ⟨cost,pos,path⟩ := execDeniedTyped call nr closed
  have db : DebugProtection w e sig b :=
    fun actual dbg ent pre => debugDeliveryProtected entry.here.boot actual dbg ent pre
  have phys := ordinaryCallPlan entry.backedVisit.forgetBacking db path fun s => s
  refine ⟨cost,pos,phys.history.weaken ?_⟩
  rintro l d ⟨span,_,v⟩
  obtain ⟨kept,filter⟩ := execDeniedFrames v
  have queues := queue.fresh entry v.history
    (fun step => (step.guarded entry.here.boot.1).toQuietCpu) kept
  have priv := v.result.selected.ready.core.priv
  have run : SlotModel.Schedule.stateWord d.cpu.external i = 1 :=
    (ProcessRun.field_load d i (off := 688) (by decide)).trans (congrArg UInt32.toBitVec v.runnable)
  have park := entry.freshLocal span priv run kept filter
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨sys,registered,_⟩ := v.commons entry.here.boot entry.src.user chk entry.src.registered
  have pick : RunGuardCold.ExecPick w e sig b k n i ip 1 l d :=
    ⟨entry.here,entry.src,v.history,by have := v.length; omega,v,v.conditions,sys,registered,
      v.peers entry.src.peers⟩
  exact ⟨⟨_,pick.answer (by decide)⟩,
    transferHeld entry.src (by rw [nr]; decide) v.state priv
      (v.frame.mono fun _ hq => role_exec i hq) (fun u ne => v.held u ne),park,queues⟩

end Kernel.Proofs.Direct.NetRun.DenialVisit
