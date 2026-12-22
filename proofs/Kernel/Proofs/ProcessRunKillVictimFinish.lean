import Kernel.Proofs.ProcessRunKillVictimPark
import Kernel.Proofs.ProcessRunKillVictimRestore
import Kernel.Proofs.ProcessRunKillVictimReplay
import Kernel.Proofs.ProcessRunKillPhysical

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessKill
open Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall PidStep OrdinaryAt AtSchedule AnswerWords
  OutsideCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j n : Nat}
  {b : PlatformState} {i : Fin 16} {ip : Addr} {t : Nat}

theorem victimTypedData (h : IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = 26) (vc : VictimCallAt (traceWith e sig b) j i t) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (OrdinaryCall w e sig) cost (j+1)
      (traceWith e sig b (j+1)) (fun l d => VictimSaved w e sig b j n i ip t l d ∧
        UserAccess.OrdinaryData d.cpu) := by
  have he := h.env
  obtain ⟨c0,_,first⟩ := h.entryDriverChecked
  have low : 202 ≤ victimCost (traceWith e sig b) j := victimCost_bound
  refine ⟨c0 + victimCost (traceWith e sig b) j,by omega,?_⟩
  refine (first.history.map (Q := OrdinaryCall w e sig)
    fun _ _ _ _ _ hit => .inl (Or.inl hit)).bind ?_
  rintro k a ⟨pre0,lo,src⟩
  have pre := pre0.map (Q := PidStep w e sig) fun _ _ _ _ _ hit => Or.inl hit.1.1
  apply ((SysTransition.Driver.Framed.follow (k := k) (sig := sig) he src.selected
    (Framed.kill_victim_routed src.origin nr vc) (.refl _)).history.map
    (Q := OrdinaryCall w e sig) fun _ _ _ _ _ t => .inl (.inr t)).weaken
  rintro l d ⟨hist,hi,sel,_,data,v,⟨y,args,base,_,call⟩,mt⟩
  have path := SysTransition.Driver.Framed.Step.path hist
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
  have sv : Kill.Saved i (view a) y (killStack y.regs y.ram) := by
    rw [← spill_killStack]
    exact Kill.Saved.spill args
  have sv2 : Kill.Saved i (view a) y v.ram := by
    rw [call.ram]
    refine sv.frame (Frame.afterWrite _ _ _ (fun _ _ => rfl) (by decide) fun q hq lo hi => ?_)
    have tf := Direct.Schedule.procTF_nat i
    simp only [BitVec.reduceToNat] at lo hi
    unfold Kill.CallerBytes Window at hq
    omega
  have sv3 : Kill.Saved i (view a) y d.cpu.external :=
    sv2.frame (mt.mem.mono fun _ hq => callerInput hq)
  obtain ⟨cov,eq,_⟩ := path.traced src.state src.covered
  refine ⟨⟨⟨h,cov,eq,?_,by omega,sel,SysTransition.History.Step.conditions path src.conditions
    sel.ready sel.kernel,mt.pc.trans call.pc,?_,?_,?_,?_,?_⟩,⟨view a,y,args,sv3⟩⟩,
    data.ordinary src.data⟩
  · exact pre.trans (path.map fun _ _ _ _ _ hit => .inr hit)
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

theorem victimTailPlan {s : Nat} {u : PlatformState} {r : Direct.ProcessRun.Regs} {x y : View}
    {tr : TraceStates} {jj : Nat}
    (he : EnvValid c6iMetalLayout e) (sel : SlotModel.Selected w e i u)
    (pc : u.cpu.RIP = 0x201077) (sp : u.cpu.GPR[4] = Kill.base)
    (exit : SlotModel.ProcessRun.ExitSaved r Kill.base 0x201e09 u.cpu.external)
    (args : OrdinaryAt tr jj i x y) (saved : Kill.Saved i x y u.cpu.external)
    (ready : Kill.stateWord u.cpu.external i = 1) :
    Resume.PlanCost e sig (SysTransition.Driver.Framed.Step w e sig) (6 + (8 + (7 + 14))) s u
      (fun _ f => SlotModel.Selected w e i f ∧ SlotModel.Kept u f ∧ SlotModel.DataKept u f ∧
        (∃ v, AtSchedule v ∧ AnswerWords i x 0 v.ram ∧ Matches v (view f)) ∧
        Frame (fun p => OutsideCall i p ∧ Inputs p) u.cpu.external f.cpu.external) := by
  have plan := SysTransition.Driver.Framed.follow (k := s) (sig := sig) he sel
    (Framed.victimRestore (x := view u) pc sp Kill.stack.area (by decide) exit) (.refl _)
  refine plan.bind (m := 8 + (7 + 14)) fun {s3 f3} post => ?_
  obtain ⟨sel3,kept3,data3,v3,rest3,mt3⟩ := post
  have f1 : Frame Inputs u.cpu.external f3.cpu.external := by
    have mm := mt3.mem
    rw [rest3.ram] at mm
    exact mm
  have savedF : Kill.Saved i x y (view f3).ram := saved.frame (f1.mono fun _ hq => callerInput hq)
  have readyF : Kill.stateWord (view f3).ram i = 1 :=
    (Kill.role_words (f1.mono fun _ hq => (role_call i hq).2) i).1.trans ready
  have pcF : (view f3).pc = 0x201e09 := mt3.pc.trans rest3.pc
  have spF : (view f3).regs[4] = 0x123fee0 := by
    rw [mt3.regs,rest3.sp]
    decide
  have plan2 := SysTransition.Driver.Framed.follow (k := s3) (sig := sig) he sel3
    (Framed.victimTail (z := view f3) args savedF readyF pcF spF) (.refl _)
  apply plan2.weaken
  rintro _ f ⟨sel4,kept4,data4,v4,⟨sched,ans,cf⟩,mt4⟩
  refine ⟨sel4,kept3.trans kept4,data3.trans data4,⟨v4,sched,ans,mt4⟩,?_⟩
  exact (f1.mono fun _ hp => hp.2).trans (Frame.trans cf (mt4.mem.mono fun _ hp => hp.2))

end Kernel.Proofs.Direct.SlotModel.ProcessKill
