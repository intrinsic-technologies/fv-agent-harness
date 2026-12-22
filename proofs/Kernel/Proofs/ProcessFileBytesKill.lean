import Kernel.Proofs.ProcessFileBytesKillReturn
import Kernel.Proofs.ProcessFileBytesKillReap
import Kernel.Proofs.ProcessFileBytesForkReturn
import Kernel.Proofs.ProcessSwitchKill

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.ProcessKill (localKillCases)
open SlotModel.SysTransition (PidStep)
open Assembly.Slice (CheckedTick AnswerStop)
open KeyHandoff (GuardCheck)
open ProcessOutside.Exec (ReleaseAlong)
open SlotModel.ProcessKill (peerCall victimSurvivorScan)
open Kernel.Proofs.OutsideKill.Kernel.Proofs.Direct.SlotModel.ProcessKill (victimTailPlan)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
set_option pp.structureInstances false

theorem killRow (history : UserScans) (schedule : ScanBound)
    (release : ReleaseAlong) : NonWriteRow (fun r => r = 26) := by
  intro w e sig b j i n ip last entry call nr cov part
  have raw : regRax (traceWith e sig b j).cpu = 26 := BitVec.eq_of_toNat_eq nr
  rcases localKillCases (traceWith e sig b) j i with ok | ⟨t,vc⟩
  · exact filePlan (resumeAnswer history schedule) entry cov part
      (ProcessOutside.KillReplay.returnedWithPeers entry call raw ok)
  have hb := entry.here.boot
  have fam : SlotModel.Kill.Family (traceWith e sig b j).cpu.external :=
    entry.prior.2.1.1.1.family
  obtain ⟨l,d,first,hiL,vs,data⟩ :=
    KeyHandoff.before_user (ProcessOutside.KillReplay.victim call raw vc) rfl entry.here.covered
      (fun hit => (hit.1.guarded hb.1).priv) part.order part.later
  have before : Protected (traceWith e sig b) (j+1) l := by
    obtain ⟨_,_,ticks⟩ := first.traced rfl entry.here.covered
    exact fun v _ q a z =>
      tickRegion (k := q) (o := obsWith e sig b q)
        (ProcessOutside.fileTickOfPid hb.1 (ticks q a z).1 (ticks q a z).2) v
  obtain ⟨s,u,ls,hiS,atU,mid,guardS,survived,reaped⟩ :=
    Kill.reap release vs.toAtVictim hb entry.src fam vc part hiL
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
  obtain ⟨r,f,len,hiR,hist,atF,sel,_,dk,sched,frame⟩ :=
    ProcessSwitch.byUser tail (fun hit => (hit.1.guarded hb.1).priv) atU (cov.mono hiS)
      hiS part.later
  have steps := hist.map (Q := SlotModel.SysTransition.Driver.Framed.Step w e sig)
    fun _ _ _ _ _ hit => hit.1
  have path := SlotModel.SysTransition.Driver.Framed.Step.path steps
  have guarded := guardS.trans (steps.map fun _ _ _ _ _ hit => hit.guarded hb.1)
  have head := vs.history.map (Q := CheckedTick w e sig b)
    fun _ _ _ _ _ hit => ⟨hit.tick b,GuardCheck.pid hit⟩
  have ending := path.map (Q := PidStep w e sig) fun _ _ _ _ _ hit => .inr hit
  have whole := (head.trans mid).trans (ending.map fun _ _ _ _ _ hit => ⟨hit.tick b,GuardCheck.pid hit⟩)
  have lower := vs.length
  have stop : AnswerStop w e sig b j i r f :=
    ⟨0,vs.toAtVictim.answer hb entry.src entry.log entry.here fam data done whole (by omega)
      path (by omega) sel dk sched frame guarded⟩
  have restored : Protected (traceWith e sig b) s r := by
    obtain ⟨_,_,files⟩ := ending.traced atU (cov.mono hiS)
    obtain ⟨_,_,ticks⟩ := hist.traced atU (cov.mono hiS)
    exact fun v _ q a z =>
      tickRegion (k := q) (o := obsWith e sig b q)
        (ProcessOutside.fileTickOfPid hb.1 (files q a z) (ticks q a z).2) v
  have kept := (before.trans survived ls).trans restored (by omega)
  refine (kept.backward (entryInvariant entry)).trans
    (resumeBlocked history schedule entry stop atF cov (by omega) hiR part ?_) hiR
  intro v ne wait
  have live : Transport.live ProcessRun.lm f v :=
    (SlotModel.ProcessRun.Orphan.frame_live (c := f) (.refl _) v).mpr (.inr wait.1)
  have lastFrame := peerCall ne frame
  obtain ⟨diff,liveD⟩ := (ie.liveAfter mem v).mp (lastFrame.live live)
  have through := victimSurvivorScan ie mem diff liveD
  exact ((vs.toAtVictim.peerFrame v ne).held.mono fun _ hp => ProcessSwitch.IssueBytes.held hp).trans
    ((through.mono fun _ hp => ProcessSwitch.IssueBytes.survivor hp).trans
      (lastFrame.held.mono fun _ hp => ProcessSwitch.IssueBytes.held hp))

end Kernel.Proofs.Direct.ProcessFileBytes
