import Kernel.Proofs.ProcessOutsideKillDriver

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.KillReplay
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.ProcessKill
open SlotModel.SysTransition (IssuedCall PidStep ScheduledAnswer AtDispatchEntry)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 900000
set_option pp.structureInstances false

abbrev DriverStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) :=
  WithMetadata (SlotModel.SysTransition.Driver.Framed.Step w e sig)

copy_replay Kernel.Proofs.OutsideKill [
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Step =>
    Kernel.Proofs.Direct.ProcessOutside.KillReplay.DriverStep,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.follow =>
    Kernel.Proofs.Direct.ProcessOutside.Save.follow,
  Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed.victimRestore =>
    Kernel.Proofs.Direct.ProcessOutside.KillReplay.victimRestore,
  Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed.victimTail =>
    Kernel.Proofs.Direct.ProcessOutside.KillReplay.victimTail
] in Kernel.Proofs.Direct.SlotModel.ProcessKill.victimTailPlan

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j n t : Nat}
  {b : PlatformState} {i : Fin 16} {ip : Addr}

private theorem handler (call : IssuedCall w e sig b j i n ip)
    {cost : Nat} {Q : View → View → Prop}
    (cert : ∀ {k a}, AtDispatchEntry w e sig b j i ip k a →
      Save.Safe.Proof cost (view a) (Q (view a))) :
    Resume.PrefixPlan e sig (WithMetadata (PidStep w e sig)) (j+1) (traceWith e sig b (j+1))
      (fun l d => ∃ k a, AtDispatchEntry w e sig b j i ip k a ∧ j+1+cost ≤ l ∧
        CoveredPrefix e sig b l ∧ traceWith e sig b l = d ∧
        Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) l d ∧
        SlotModel.Selected w e i d ∧ UserAccess.OrdinaryData d.cpu ∧ UserRun.Conditions w sig l d ∧
        (∀ p, Frame (UserState.Reads p) (traceWith e sig b (j+1)).cpu.external d.cpu.external) ∧
        ∃ v, Q (view a) v ∧ Matches v (view d)) := by
  obtain ⟨_,_,first⟩ := call.entryDriverChecked
  apply (first.history.toPrefix.map (Q := WithMetadata (PidStep w e sig))
    fun _ _ _ _ _ hit => ⟨.inl hit.1.1,(SlotModel.SysTransition.Driver.Framed.entryFrame hit).mono
      fun _ hp => Save.Words.input _ (.inr hp)⟩).bind
  rintro k a ⟨pre0,lo,src⟩
  have pre := pre0.map (Q := PidStep w e sig) fun _ _ _ _ _ hit => Or.inl hit.1.1
  have plan := Save.follow (k := k) (sig := sig) call.env src.selected (cert src) (.refl _)
  apply (plan.history.toPrefix.map (Q := WithMetadata (PidStep w e sig))
    fun _ _ _ _ _ hit => ⟨.inr hit.1.1.1.1,hit.2⟩).weaken
  rintro l d ⟨hist,hi,sel,_,data,out⟩
  have path := SlotModel.SysTransition.Driver.Framed.Step.path
    (hist.map fun _ _ _ _ _ hit => hit.1)
  obtain ⟨cov,eq,_⟩ := path.traced src.state src.covered
  exact ⟨k,a,src,by omega,cov,eq,pre.trans (path.map fun _ _ _ _ _ hit => .inr hit),
    sel,data.ordinary src.data,SlotModel.SysTransition.History.Step.conditions path src.conditions
      sel.ready sel.kernel,SlotModel.ProcessRun.dispatch_reads call.env sel.ready.world
      (pre0.map fun _ _ _ _ _ hit => hit.1.1.1.1.1) path,out⟩

theorem returned (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = 26)
    (ok : (∃ v cost, Rejected (traceWith e sig b) j v cost) ∨ ScanCall (traceWith e sig b) j i) :
    Resume.PrefixPlan e sig FileTick (j+1) (traceWith e sig b (j+1))
      (Assembly.Slice.AnswerStop w e sig b j i) := by
  have hcost : ∃ cost, 224 ≤ cost ∧ ∀ {k a}, AtDispatchEntry w e sig b j i ip k a →
      Save.Safe.Proof cost (view a) (fun z => ∃ r, KillAnswer i (view a) r z) := by
    rcases ok with ⟨v,cost,rej⟩ | sc
    · exact ⟨cost,rej.bound,fun ent =>
        (KillReplay.kill_answer ent.origin nr rej).weaken fun _ hz => ⟨v,hz⟩⟩
    · have bound := scanTotal_bound (s := traceWith e sig b) (j := j) (i := i)
      exact ⟨scanTotal (traceWith e sig b) j i,by omega,fun ent =>
        (KillReplay.kill_answer_scan ent.origin nr sc).weaken fun _ ⟨r,ans,_⟩ => ⟨r,ans⟩⟩
  obtain ⟨cost,low,cert⟩ := hcost
  have run := handler (Q := fun x z => ∃ r, KillAnswer i x r z) call cert
  apply (run.map (Q := FileTick) fun _ _ _ _ _ hit =>
    fileTickOfPid entry.here.boot.1 hit.1 hit.2).weaken
  rintro l d ⟨_,a,ent,hi,cov,eq,hist,sel,data,conditions,reads,v,⟨r,out⟩,mt⟩
  have atSched := out.serviced ent.origin mt
  have answer : ScheduledAnswer w e (traceWith e sig b) j i r d := by
    refine ⟨sel,data,atSched.toAtSchedule,?_,atSched.guards⟩
    intro t ht
    have word := atSched.words t ht
    rw [show (view a).regs = (view (traceWith e sig b (j+1))).regs from ent.regs] at word
    exact word
  have visit : KillVisit w e sig b j n i ip r l d :=
    ⟨call,nr,by omega,cov,eq,hist,answer,conditions,fun p hp =>
      (mt.mem p hp.2).trans ((out.frame p hp.1).trans (ent.frame p hp.2)),reads⟩
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨sys,reg⟩ := visit.commons entry.here.boot entry.src.user chk entry.src.registered
  have pick : KillPick w e sig b j n i ip r 1 l d :=
    ⟨entry.here,entry.src,hist,by omega,visit,sys,reg,visit.peers entry.src.peers⟩
  exact ⟨r,pick.answer (by decide)⟩

theorem victim (h : IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = 26) (vc : VictimCallAt (traceWith e sig b) j i t) :
    Resume.PrefixPlan e sig (WithMetadata (PidStep w e sig)) (j+1) (traceWith e sig b (j+1))
      (fun l d => VictimSaved w e sig b j n i ip t l d ∧ UserAccess.OrdinaryData d.cpu) := by
  have low : 202 ≤ victimCost (traceWith e sig b) j := victimCost_bound
  apply (handler (cost := victimCost (traceWith e sig b) j)
    (Q := fun x z => ∃ y, SlotModel.SysTransition.OrdinaryAt (traceWith e sig b) j i x y ∧
      ∃ base, ScanBase y.regs base ∧ VictimCall base (killStack y.regs y.ram) t z)
    h fun src => KillReplay.kill_victim_routed src.origin nr vc).weaken
  rintro l d ⟨_,a,src,hi,cov,eq,hist,sel,data,conditions,_,v,⟨y,args,base,_,call⟩,mt⟩
  have fk := killStack_frame y.regs y.ram
  have under : Frame (fun p => (outsideKill i p ∧ ¬ Window 0x123fed8 8 p) ∧ Inputs p)
      (view a).ram (killStack y.regs y.ram) :=
    fun p hp => (fk p hp.1.1.2).trans (args.frame p ⟨hp.1.1.1,hp.2⟩)
  have fr : Frame (fun p => (outsideKill i p ∧ ¬ Window 0x123fed8 8 p) ∧ Inputs p)
      (view a).ram v.ram := by
    rw [call.ram]
    refine Frame.afterWrite _ _ _ under (by decide) fun p hp lo hi => hp.1.2 ?_
    simp only [BitVec.reduceToNat] at lo hi
    unfold Window
    omega
  have sv : SlotModel.Kill.Saved i (view a) y (killStack y.regs y.ram) := by
    rw [← spill_killStack]
    exact SlotModel.Kill.Saved.spill args
  have sv2 : SlotModel.Kill.Saved i (view a) y v.ram := by
    rw [call.ram]
    refine sv.frame (Frame.afterWrite _ _ _ (fun _ _ => rfl) (by decide) fun q hq lo hi => ?_)
    have tf := Direct.Schedule.procTF_nat i
    simp only [BitVec.reduceToNat] at lo hi
    unfold SlotModel.Kill.CallerBytes Window at hq
    omega
  have sv3 : SlotModel.Kill.Saved i (view a) y d.cpu.external :=
    sv2.frame (mt.mem.mono fun _ hq => callerInput hq)
  refine ⟨⟨⟨h,cov,eq,hist,by omega,sel,conditions,mt.pc.trans call.pc,?_,?_,?_,?_,?_⟩,
    ⟨view a,y,args,sv3⟩⟩,data⟩
  · change (view d).regs[4] = _
    rw [mt.regs]
    exact call.sp
  · change (view d).regs[7] = _
    rw [mt.regs]
    exact call.arg
  · change (view d).regs[6] = _
    rw [mt.regs]
    exact call.signal
  · refine (mt.mem.load (FamilyWait4.stackIn 0x123fed8 (by decide) (by decide))).trans ?_
    rw [call.ram]
    exact read_back _ _ _ (by decide) (by decide)
  · intro p hp
    exact (mt.mem p hp.2).trans ((fr p hp).trans (src.frame p hp.2))

end Kernel.Proofs.Direct.ProcessOutside.KillReplay
