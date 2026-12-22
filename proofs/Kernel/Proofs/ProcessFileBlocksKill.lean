import Kernel.Proofs.ProcessFileBlocksFault
import Kernel.Proofs.ProcessSwitchKill

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessKill
open Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.ProcessSwitch
open Kernel.Proofs.Direct.ProcessFiles.Regular
open Kernel.Proofs.Direct.SlotModel.SysTransition (OutsideCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

theorem killAccount {P : Ram → Prop}
    (keep : ∀ {i m n}, Frame (fun q => Direct.FsRun.Records q ∧ OutsideCall i q) m n → P m → P n)
    (settle : ∀ {w e sig l d i v q z m}, Kill.InactiveExit w e sig l d i v q z →
      Frame Inputs (SlotModel.ProcessRun.Orphan.result z.cpu.external v 9) m →
      P d.cpu.external → P m)
    (resume : AfterAnswer P) : CallRow P (fun nr => nr = 26) := by
  intro w e sig b j i n ip last entry call num cov next old
  have nr : regRax (traceWith e sig b j).cpu = 26 := BitVec.eq_of_toNat_eq num
  have lt := next.order
  have user := next.user
  have ent := handlerEntry entry
  have hb := ent.here.boot
  have src := ent.src
  have chk := (ent.log.user src.user.cpu.ready.slot.user.cpl).1
  rcases localKillCases (traceWith e sig b) j i with kind | ⟨t,vc⟩
  · obtain ⟨_,_,path⟩ := killTyped call nr kind
    have phys := ordinaryCallPlan ent (debugProtection hb) path fun s => s
    obtain ⟨l,d,lo,hi,_,_,r,visit⟩ := byUser phys (fun s => s.priv) rfl ent.here.covered lt user
    obtain ⟨sys,registered⟩ := visit.commons hb src.user chk src.registered
    have pick : KillPick w e sig b j n i ip r 1 l d :=
      ⟨ent.here,src,visit.history,by have := visit.length; omega,visit,sys,registered,
        visit.peers src.peers⟩
    apply resume entry (pick.answer (by decide)) cov next (by omega) hi
    refine keep (i := i) (visit.frame.mono ?_) old
    intro p hp
    have := hp.1.2
    exact ⟨⟨hp.2,by unfold Window; omega⟩,hp.1.input⟩
  have fam : Kill.Family (traceWith e sig b j).cpu.external := ent.prior.2.family
  obtain ⟨dev0,reg0⟩ := src.user.system.device.covered hb chk ent.here.covered src.registered
  obtain ⟨_,_,p1⟩ := victimIssuedData call nr vc
  have phys1 := ordinaryCallPlan ent (debugProtection hb) p1 fun s => s
  obtain ⟨l,d,lo1,hi1,span1,_,vs,data,x,y,args,saved,original⟩ :=
    byUser phys1 (fun s => s.priv) rfl ent.here.covered lt user
  have cut1 := ent.cut span1
  have seen : ∃ t ≤ l, (traceWith e sig b t).cpu.CPL = 3 :=
    ⟨j,cut1.order,src.user.cpu.ready.slot.user.cpl⟩
  have pre : Span e sig (RunService.GuardedCpu w e sig) (j+1) (traceWith e sig b (j+1)) l d :=
    vs.history.map fun _ _ _ _ _ s => s.guarded hb.1
  have roles := (SlotModel.ProcessRun.exec_interval vs.issued hb src.user chk src.registered
    vs.history).2.2.1
  obtain ⟨m1,reap⟩ := vs.reapMx hb src fam vc
  have lifted := SlotModel.ProcessExit.VisitExitGroup.reapPlanOrigin cut1 seen
    ⟨j+1,_,dev0,reg0,ent.here.covered,pre⟩ roles reap.history
  obtain ⟨s,u,lo2,hi2,span2,_,reapSpan,_,reaped⟩ :=
    byUser lifted (fun t => t.priv) vs.state vs.covered hi1 user
  have reaped' := reaped
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,ie,_,cpath,machine,cache,dataK,root,pc,regs,mem⟩,_,_⟩ := reaped
  have cutS := cut1.advanceSeen seen span2
  have seenS : ∃ t ≤ s, (traceWith e sig b t).cpu.CPL = 3 :=
    ⟨j,by have := cut1.order; omega,src.user.cpu.ready.slot.user.cpl⟩
  have guardS : Span e sig (RunService.GuardedCpu w e sig) l d s u :=
    reapSpan.map fun _ _ _ _ e' st => (st.checks (b := b) hb.1 e').2
  have originS : ServiceOrigin w e sig b s u := ⟨j+1,_,dev0,reg0,ent.here.covered,pre.trans guardS⟩
  obtain ⟨exitU,savedU⟩ := Kill.scanSaved mem ie.saved (saved.frame ie.caller)
  have tsel : Trap.Selected w e i u := ⟨machine.ready,machine.seg,machine.system,machine.image,
    root.trans ie.selected.root,machine.memory,machine.off⟩
  have selU := Kill.resumeSlot (ie.path.trans cpath) tsel (ie.caches.trans cache)
    (ie.data.trans dataK) vs.selected.kernel
  have spU : u.cpu.GPR[4] = Kill.base := (regs 4 (by decide) (by decide)).trans ie.sp
  have readyU : Kill.stateWord u.cpu.external i = 1 :=
    (Kill.scanResult mem ie.victim (ie.order (vs.family fam))).2.1
  have tailF := victimTailPlan (s := s) (sig := sig) hb.2.1 selU pc spU exitU args savedU readyU
  have tailP := ordinaryCallPlanAt cutS seenS originS (debugProtection hb)
    (tailF.history.map (Q := OrdinaryCall w e sig) fun _ _ _ _ _ st => .inl (.inr st)) fun st => st
  obtain ⟨r,f,lo3,hi3,span3,_,hist,lo4,sel4,_,dk4,sched,frame⟩ :=
    byUser tailP (fun t => t.priv) cutS.actual cutS.covered hi2 user
  have whole := (span1.trans span2).trans span3
  have guarded : Span e sig (RunService.GuardedCpu w e sig) l d r f :=
    guardS.trans (hist.map fun _ _ _ _ _ st => st.guarded hb.1)
  have ans := vs.answer hb src ent.log ent.here fam data reaped'
    (whole.map fun _ _ _ _ _ hit => hit.transport.1.1.1) (by omega)
    (SysTransition.Driver.Framed.Step.path hist) (by omega) sel4 dk4 sched frame guarded
  have before : P d.cpu.external := by
    refine keep (i := i) (vs.frame.mono ?_) old
    intro p hp
    have := hp.1.2
    exact ⟨⟨⟨hp.2,by unfold Window; omega⟩,by unfold Window; omega⟩,hp.1.input⟩
  exact resume entry ans cov next (by omega) hi3
    (keep (i := i) (frame.mono fun _ hp => ⟨hp.2,hp.1.input⟩) (settle ie mem before))

end Kernel.Proofs.Direct.SlotModel.ProcessKill

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs
open SlotModel.SysSeek (ReadByte onReads)
open SlotModel.FaultDispatch (ExitStack)
open SlotModel.ProcessRun (Released)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem Regular.killRow {P : Ram → Prop}
    (frame : ∀ {r s}, Frame ReadByte r s → P r → P s)
    (release : ∀ {u v : View} {slot : Fin 16} {ad pc : Addr},
      P u.ram → ExitStack ad → Released u slot ad pc v → P v.ram)
    (resume : Regular.AfterAnswer P) : Regular.CallRow P (fun nr => nr = 26) := by
  refine SlotModel.ProcessKill.killAccount ?_ ?_ resume
  · intro i m n fr old
    refine frame (fr.mono ?_) old
    intro p hp
    refine ⟨?_,(onReads i hp).2⟩
    rcases hp with tab | area
    · exact tab.records
    exact ⟨by omega,by omega⟩
  intro w e sig l d i v q z m ie mem old
  obtain ⟨_,_,_,entry,out⟩ := ie.splitAt
  obtain ⟨_,rel,mt⟩ := entry.release
  have updated := release (u := view d) old SlotModel.Kill.stack rel
  exact frame ((mt.mem.mono fun _ hp => ReadByte.input hp).trans
    (Regular.orphanReads SlotModel.Kill.stack out.clean mem)) updated

theorem WriteLeaf.CheckedBlocks.killRow (answer : Regular.AfterAnswer WriteLeaf.CheckedBlocks) :
    Regular.CallRow WriteLeaf.CheckedBlocks (fun nr => nr = 26) :=
  Regular.killRow (P := WriteLeaf.CheckedBlocks) (fun fr old => old.read fr)
    (fun old ha done => old.exit ha done) answer

end Kernel.Proofs.Direct.ProcessFiles
