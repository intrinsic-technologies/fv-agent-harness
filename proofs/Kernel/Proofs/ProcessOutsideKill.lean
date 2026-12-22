import Kernel.Proofs.ProcessOutsideKillCall
import Kernel.Proofs.ProcessOutsideKillReap
import Kernel.Proofs.ProcessRunKillVictimAnswer
import Kernel.Proofs.AssemblyLocalKill

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.ProcessKill (localKillCases)
open SlotModel.SysTransition (PidStep)
open Assembly.Slice (CheckedTick AnswerStop)
open KeyHandoff (GuardCheck)
open Kernel.Proofs.OutsideKill.Kernel.Proofs.Direct.SlotModel.ProcessKill (victimTailPlan)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000
set_option pp.structureInstances false

theorem killRow (release : ProcRelease) : Row (fun r => r = 26) := by
  intro w e sig b j i n ip last entry call nr _ lt
  have raw : regRax (traceWith e sig b j).cpu = 26 := BitVec.eq_of_toNat_eq (by rw [nr]; rfl)
  rcases localKillCases (traceWith e sig b) j i with ok | ⟨t,vc⟩
  · exact ofFilePlan entry lt (KillReplay.returned entry call raw ok)
  have hb := entry.here.boot
  have fam : SlotModel.Kill.Family (traceWith e sig b j).cpu.external :=
    entry.prior.2.1.1.1.family
  let updates : Check := fun _ a c _ => ProcessFiles.Update a.cpu.external c.cpu.external
  refine fromPlan (P := updates) (R := AnswerStop w e sig b j i) entry lt ?_
    (Preserves.of_step fun _ hit => hit) (fun _ done => .answer done)
  apply ((KillReplay.victim call raw vc).map (Q := updates)
    fun _ _ _ _ _ hit => metadata hit.2).bind
  rintro l d ⟨vs,data⟩
  apply ((KillReplay.reap release vs.toAtVictim hb entry.src fam vc).history.map (Q := updates)
    fun _ _ _ _ _ hit => hit.2).bind
  rintro s u ⟨reapSpan,reaped⟩
  have done := reaped
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,ie,_,cpath,machine,cache,dataK,root,pc,regs,mem⟩,_,_⟩ := reaped
  obtain ⟨x,y,args,saved⟩ := vs.saved
  obtain ⟨exitU,savedU⟩ := SlotModel.Kill.scanSaved mem ie.saved (saved.frame ie.caller)
  have tsel : SlotModel.Trap.Selected w e i u := ⟨machine.ready,machine.seg,machine.system,
    machine.image,root.trans ie.selected.root,machine.memory,machine.off⟩
  have selU := SlotModel.Kill.resumeSlot (ie.path.trans cpath) tsel (ie.caches.trans cache)
    (ie.data.trans dataK) vs.selected.kernel
  have spU : u.cpu.GPR[4] = SlotModel.Kill.base := (regs 4 (by decide) (by decide)).trans ie.sp
  have readyU : SlotModel.Kill.stateWord u.cpu.external i = 1 :=
    (SlotModel.Kill.scanResult mem ie.victim (ie.order (vs.toAtVictim.family fam))).2.1
  have tail := victimTailPlan (s := s) (sig := sig) hb.2.1 selU pc spU exitU args savedU readyU
  apply (tail.history.toPrefix.map (Q := updates) fun _ _ _ _ _ hit => metadata hit.2).weaken
  rintro r f ⟨hist,len,sel,_,dk,sched,frame⟩
  have steps := hist.map (Q := SlotModel.SysTransition.Driver.Framed.Step w e sig)
    fun _ _ _ _ _ hit => hit.1
  have path := SlotModel.SysTransition.Driver.Framed.Step.path steps
  have guardS := reapSpan.map (Q := RunService.GuardedCpu w e sig)
    fun _ _ _ _ edge hit => (hit.1.checks (b := b) hb.1 edge).2
  have guarded := guardS.trans (steps.map fun _ _ _ _ _ hit => hit.guarded hb.1)
  have head := vs.history.map (Q := CheckedTick w e sig b)
    fun _ _ _ _ _ hit => ⟨hit.tick b,GuardCheck.pid hit⟩
  have mid := reapSpan.map (Q := CheckedTick w e sig b)
    fun _ _ _ _ edge hit => (hit.1.checks (b := b) hb.1 edge).1.1.1
  have ending := path.map (Q := PidStep w e sig) fun _ _ _ _ _ hit => .inr hit
  have whole := (head.trans mid).trans (ending.map fun _ _ _ _ _ hit => ⟨hit.tick b,GuardCheck.pid hit⟩)
  have lower := vs.length
  have order := SlotModel.FaultDispatch.RolesCut.span_le reapSpan
  exact ⟨0,vs.toAtVictim.answer hb entry.src entry.log entry.here fam data done whole (by omega)
    path (by omega) sel dk sched frame guarded⟩

end Kernel.Proofs.Direct.ProcessOutside
