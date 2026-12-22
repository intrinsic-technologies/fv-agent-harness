import Kernel.Proofs.ProcessRunKillVictimLocal
import Kernel.Proofs.AssemblyQueueRow
import Kernel.Proofs.AssemblyLocalKill
import Kernel.Proofs.ProcessRunKillVictimAnswer
import Kernel.Proofs.ProcessRunVisitAt
import Kernel.Proofs.VisitExitGroupTail

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessKill
open Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.SlotModel.SysTransition (OutsideCall SavedFrame)
open Direct.Schedule (procTF_nat OutsideTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

omit [Kernel.Proofs.NetworkConfig] in
theorem tx_input {p : Addr} (hp : EgressRun.TxIndices p) : Inputs p :=
  .inl (.inl (by unfold EgressRun.TxIndices Window at hp; omega))

omit [Kernel.Proofs.NetworkConfig] in
theorem tx_call (i : Fin 16) {p : Addr} (hp : EgressRun.TxIndices p) : OutsideCall i p ∧ Inputs p := by
  refine ⟨?_,tx_input hp⟩
  have tf := procTF_nat i
  unfold EgressRun.TxIndices Window at hp
  unfold OutsideCall OutsideTF Window
  omega

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j l n q : Nat}
  {b d z u : PlatformState} {i v : Fin 16} {ip : Addr} {t : Nat}

theorem victimTx (out : Kill.InactiveExit w e sig l d i v q z)
    (mem : Frame Inputs (ProcessRun.Orphan.result z.cpu.external v 9) u.cpu.external) :
    Frame EgressRun.TxIndices d.cpu.external u.cpu.external := by
  obtain ⟨_,_,_,rel,clean⟩ := out.splitAt
  obtain ⟨_,run,mt⟩ := rel.release
  have ha := Kill.stack
  refine Frame.trans (Frame.trans (Frame.trans ((run.frame ha).mono ?_)
    (mt.mem.mono fun _ hp => tx_input hp)) (clean.clean.effect.frame.mono ?_))
    (Frame.trans ((ProcessRun.Orphan.result_fixed _ v 9).mono ?_) (mem.mono fun _ hp => tx_input hp))
  · intro r hp
    have := ha.lo
    unfold EgressRun.TxIndices Window at hp
    unfold ProcessRun.releaseFixed FsRecovery.Close.OutsideTable Window
    refine ⟨?_,?_,?_,?_⟩ <;> omega
  · intro r hp
    have := ha.lo
    have := ha.bottom
    have := (SlotInit.bounds v 3 (by decide)).1
    have := UserMap.count_nat v
    refine ⟨tx_input hp,?_⟩
    unfold EgressRun.TxIndices Window at hp
    unfold UserMap.leaves Window
    omega
  · intro r hp
    unfold EgressRun.TxIndices Window at hp
    unfold ProcessRun.Orphan.fixed Window
    exact ⟨fun _ => by omega,by omega⟩

namespace AtVictim
variable (h : AtVictim w e sig b j n i ip t l d)
include h

theorem txFrame :
    Frame EgressRun.TxIndices (traceWith e sig b (j+1)).cpu.external d.cpu.external := by
  intro p hp
  have inp := tx_input hp
  have tf := procTF_nat i
  refine (h.frame p ⟨⟨⟨?_,?_⟩,?_⟩,inp⟩).trans (h.issued.call.frame p inp).symm
  all_goals
    unfold EgressRun.TxIndices Window at hp
    try unfold OutsideCall OutsideTF
    unfold Window
    omega

end AtVictim

theorem victimQueue (db : ∀ {w e sig b}, Booted pin w e b → DebugProtection w e sig b) :
    QueueRow (fun r i s k => r = 26 ∧ ∃ t, VictimCallAt s k i t) Assembly.Slice.AnswerStop := by
  intro w e sig b j i n ip entry call ok queue
  have ent := entry.backedVisit.forgetBacking
  obtain ⟨nr0,t,vc⟩ := ok
  have nr : regRax (traceWith e sig b j).cpu = 26 := BitVec.eq_of_toNat_eq (by rw [nr0]; rfl)
  have hb : Booted pin w e b := ent.here.boot
  have fam : Kill.Family (traceWith e sig b j).cpu.external := ent.prior.2.family
  have src := ent.src
  have chk := (ent.log.user src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨dev0,reg0⟩ := src.user.system.device.covered hb chk ent.here.covered src.registered
  obtain ⟨c1,pos1,p1⟩ := victimTypedData call nr vc
  have phys1 := ordinaryCallPlan ent (db hb) p1 fun s => s
  refine PhysicalPlan.after ⟨c1,pos1,phys1.history⟩ fun {l d} first => ?_
  obtain ⟨span1,lo1,vs,data⟩ := first
  have cut1 := ent.cut span1
  have seen : ∃ t ≤ l, (traceWith e sig b t).cpu.CPL = 3 :=
    ⟨j,cut1.order,src.user.cpu.ready.slot.user.cpl⟩
  have pre : Span e sig (RunService.GuardedCpu w e sig) (j+1) (traceWith e sig b (j+1)) l d :=
    vs.history.map fun _ _ _ _ _ s => s.guarded hb.1
  have roles := (SlotModel.ProcessRun.exec_interval vs.issued hb src.user chk src.registered
    vs.history).2.2.1
  obtain ⟨m1,reap⟩ := vs.toAtVictim.reapMx hb src fam vc
  have lifted := SlotModel.ProcessExit.VisitExitGroup.reapPlanOrigin cut1 seen
    ⟨j+1,_,dev0,reg0,ent.here.covered,pre⟩ roles reap.history
  have park1 := vs.toAtVictim.parkLocal entry span1
  obtain ⟨m,pos,plan⟩ := SlotModel.ProcessExit.bindPositive (S := fun r f =>
      Assembly.Slice.AnswerStop w e sig b j i r f ∧ Transfer (traceWith e sig b) j r ∧
        RunGuardCold.ParkLocal (traceWith e sig b) r f ∧ QueueCut e sig b r f) lifted.history
        fun {s u} out => by
    obtain ⟨span2,lo2,reapSpan,_,reaped⟩ := out
    have reaped' := reaped
    obtain ⟨⟨_,_,_,_,_,_,_,_,_,ie,_,cpath,machine,cache,dataK,root,pc,regs,mem⟩,_,_⟩ := reaped
    have cutS := cut1.advanceSeen seen span2
    have seenS : ∃ t ≤ s, (traceWith e sig b t).cpu.CPL = 3 :=
      ⟨j,by have := cut1.order; omega,src.user.cpu.ready.slot.user.cpl⟩
    have guardS : Span e sig (RunService.GuardedCpu w e sig) l d s u :=
      reapSpan.map fun _ _ _ _ e' st => (st.checks (b := b) hb.1 e').2
    have originS : ServiceOrigin w e sig b s u := ⟨j+1,_,dev0,reg0,ent.here.covered,pre.trans guardS⟩
    obtain ⟨x,y,args,saved⟩ := vs.saved
    obtain ⟨exitU,savedU⟩ := Kill.scanSaved mem ie.saved (saved.frame ie.caller)
    have tsel : Trap.Selected w e i u := ⟨machine.ready,machine.seg,machine.system,machine.image,
      root.trans ie.selected.root,machine.memory,machine.off⟩
    have selU := Kill.resumeSlot (ie.path.trans cpath) tsel (ie.caches.trans cache)
      (ie.data.trans dataK) vs.selected.kernel
    have spU : u.cpu.GPR[4] = Kill.base := (regs 4 (by decide) (by decide)).trans ie.sp
    have readyU : Kill.stateWord u.cpu.external i = 1 :=
      (Kill.scanResult mem ie.victim (ie.order (vs.toAtVictim.family fam))).2.1
    have tailF := victimTailPlan (s := s) (sig := sig) hb.2.1 selU pc spU exitU args savedU readyU
    have tailP := ordinaryCallPlanAt cutS seenS originS (db hb)
      (tailF.history.map (Q := OrdinaryCall w e sig) fun _ _ _ _ _ st => .inl (.inr st)) fun st => st
    refine ⟨_,by omega,tailP.history.weaken ?_⟩
    rintro r f ⟨span3,lo3,hist,lo4,sel4,_,dk4,sched,frame⟩
    have whole := (span1.trans span2).trans span3
    obtain ⟨_,atF,_⟩ := whole.traced rfl ent.here.covered
    have priv : f.cpu.CPL = 0 := sel4.ready.core.priv
    have guarded : Span e sig (RunService.GuardedCpu w e sig) l d r f :=
      guardS.trans (hist.map fun _ _ _ _ _ st => st.guarded hb.1)
    have ans := vs.toAtVictim.answer hb src ent.log ent.here fam data reaped'
      (whole.map fun _ _ _ _ _ hit => hit.transport.1.1.1) (by omega)
      (SysTransition.Driver.Framed.Step.path hist) (by omega) sel4 dk4 sched frame guarded
    have rx : Frame RunService.CounterBytes (traceWith e sig b (j+1)).cpu.external f.cpu.external :=
      (((vs.toAtVictim.driver.trans (ie.scanDriver mem)).trans
        (frame.mono fun _ hp => let c := driver_low i hp; ⟨c.1,c.2.1⟩)).mono fun _ hp => .inl hp)
    have tx : Frame EgressRun.TxIndices (traceWith e sig b (j+1)).cpu.external f.cpu.external :=
      (vs.toAtVictim.txFrame.trans (victimTx ie mem)).trans (frame.mono fun _ hp => tx_call i hp)
    have qf : QueueCut e sig b r f :=
      (queue.entry entry).guarded hb dev0.scheduled (pre.trans guarded) rx tx
    refine ⟨⟨_,ans⟩,victimTransfer src nr (by omega) atF priv
      (vs.toAtVictim.survive ie mem frame) (victimDead ie mem frame),?_,qf⟩
    have svcS := RunGuardCold.ExitReapTick.service reapSpan hb.1 vs.state vs.covered park1.1
      (victimSaved ie mem 0)
    have roleFr : Frame RoleBytes u.cpu.external f.cpu.external :=
      frame.mono fun _ hq => ⟨(role_call i hq).1.1,(role_call i hq).2⟩
    have run : SlotModel.Schedule.stateWord f.cpu.external i = 1 :=
      (Kill.role_words roleFr i).1.trans readyU
    have keep : field f 0 lm.procStateOff = 2 →
        field u 0 lm.procStateOff = 2 ∧ Frame (SavedFrame 0) u.cpu.external f.cpu.external := by
      intro st
      have ne0 : (0 : Fin 16) ≠ i := by
        rintro eq
        have two : SlotModel.Schedule.stateWord f.cpu.external 0 = 2 :=
          (field_load f 0 (off := 688) (by decide)).trans (congrArg UInt32.toBitVec st)
        rw [eq] at two
        exact (by decide : (1 : BitVec 32) ≠ 2) (run.symm.trans two)
      exact RunGuardCold.ParkSlot.service ⟨(Kill.role_words roleFr 0).1,
        frame.mono fun _ hp => saved_call ne0 hp⟩ st
    have atS := cutS.actual
    subst atS
    have waitR := svcS.wait.kernel cutS.covered rfl span3 priv keep
    have ep := ((victimReapMemory ie mem).trans (tailReapMemory frame)).endpoint hb vs.state guarded
    refine ⟨⟨waitR,?_⟩,park1.2.after ep⟩
    rw [atF]
    exact svcS.parent.frame roleFr
  exact ⟨_,by omega,plan⟩

theorem killQueueOf
    (rest : QueueRow (fun r i s k => r = 26 ∧ ((∃ v cost, Rejected s k v cost) ∨ ScanCall s k i))
      Assembly.Slice.AnswerStop)
    (victim : QueueRow (fun r i s k => r = 26 ∧ ∃ t, VictimCallAt s k i t) Assembly.Slice.AnswerStop) :
    QueueRow (fun r _ _ _ => r = 26) Assembly.Slice.AnswerStop := by
  intro w e sig b k i n ip ent call nr queue
  rcases localKillCases (traceWith e sig b) k i with hit | hit
  · exact rest ent call ⟨nr,hit⟩ queue
  · exact victim ent call ⟨nr,hit⟩ queue

end Kernel.Proofs.Direct.SlotModel.ProcessKill
