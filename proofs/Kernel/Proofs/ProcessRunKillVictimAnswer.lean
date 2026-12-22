import Kernel.Proofs.ProcessRunKillVictimFinish
import Kernel.Proofs.ProcessRunKillVictimReapMx
import Kernel.Proofs.ProcessDescriptorsSweep
import Kernel.Proofs.ProcessDescriptorsPid

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessKill
open Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtSchedule AnswerWords OutsideCall)
open Kernel.Proofs.Direct.SlotModel.FaultDispatch.RolesCut (TrapScanStep)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseP UsedAt Retains)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j l n q r : Nat}
  {b d z u f : PlatformState} {i v : Fin 16} {ip : Addr} {t : Nat}

theorem victimDead (out : Kill.InactiveExit w e sig l d i v q z)
    (mem : Frame Inputs (ProcessRun.Orphan.result z.cpu.external v 9) u.cpu.external)
    (tail : Frame (fun p => OutsideCall i p ∧ Inputs p) u.cpu.external f.cpu.external) :
    ¬ Transport.live ProcessRun.lm f v := by
  intro now
  have ne : v ≠ i := fun eq => out.victim.distinct eq.symm
  exact ((out.liveAfter mem v).mp ((peerCall ne tail).live now)).1 rfl

theorem victimTransfer (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (nr : regRax (traceWith e sig b j).cpu = 26) (le : j ≤ r) (atF : traceWith e sig b r = f)
    (priv : f.cpu.CPL = 0) (surv : Survive i v.val (traceWith e sig b j).cpu.external f.cpu.external)
    (dead : ¬ Transport.live ProcessRun.lm f v) : Transfer (traceWith e sig b) j r := by
  rintro u (refused | ⟨wait,other⟩) live
  · have away : regRax (traceWith e sig b j).cpu ≠ 34 ∧ regRax (traceWith e sig b j).cpu ≠ 35 ∧ regRax (traceWith e sig b j).cpu ≠ 36 := by
      rw [nr]; decide
    exact (refused.2.2.elim (fun h => h.elim away.1 away.2.1) away.2.2).elim
  have ne : u ≠ i := by
    intro eq
    subst u
    exact other ⟨src.user.cpu.ready.slot.user.cpl,src.user.cpu.ready.slot.active⟩
  have nt : u.val ≠ v.val := by
    intro eq
    have same : u = v := Fin.ext eq
    subst same
    have at_r := live r le (Nat.le_refl _)
    rw [atF] at at_r
    exact dead at_r
  rw [atF]
  refine ⟨fun active => ?_,fun _ => let q := surv u ne nt wait.1 wait.2; ⟨q.1,q.2⟩⟩
  have bad := active.1
  rw [priv] at bad
  contradiction

namespace AtVictim
variable (h : AtVictim w e sig b j n i ip t l d)
include h

theorem survive (out : Kill.InactiveExit w e sig l d i v q z)
    (mem : Frame Inputs (ProcessRun.Orphan.result z.cpu.external v 9) u.cpu.external)
    (tail : Frame (fun p => OutsideCall i p ∧ Inputs p) u.cpu.external f.cpu.external) :
    Survive i v.val (traceWith e sig b j).cpu.external f.cpu.external := by
  have s1 : Survive i v.val (traceWith e sig b j).cpu.external d.cpu.external :=
    Survive.held fun _ ne => h.frame.mono fun _ hq =>
      let o := held_outside ne hq; ⟨⟨⟨o.1,o.2.1⟩,o.2.2⟩,hq.input⟩
  have s2 : Survive i v.val d.cpu.external u.cpu.external := by
    intro s _ nt run pend
    have nv : s ≠ v := fun eq => nt (congrArg Fin.val eq)
    have park := out.parkedAfter
      (show SlotModel.Schedule.Parked s _ _ d.cpu.external from ⟨run,rfl,rfl,pend.2⟩) nv mem
    exact ⟨park.run,park.rax.trans pend.1,park.mode⟩
  have s3 : Survive i v.val u.cpu.external f.cpu.external :=
    Survive.held fun _ ne => tail.mono fun _ hq => ⟨(held_outside ne hq).1,hq.input⟩
  exact s1.trans (s2.trans s3)

end AtVictim

omit [Kernel.Proofs.NetworkConfig] in
theorem current_call (i : Fin 16) : Inside (fun p => OutsideCall i p ∧ Inputs p) 0x20d1f0 4 := by
  refine ⟨by decide,by decide,fun p lo hi => ?_⟩
  have g : SysTransition.GuardBytes p := .inl (by
    unfold Window
    simp only [BitVec.reduceToNat] at lo hi
    omega)
  exact ⟨g.outside i,g.input⟩

namespace AtVictim
variable (h : AtVictim w e sig b j n i ip t l d)
include h

theorem answer {s : Nat} {x : View} (hb : Booted pin w e b)
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (log : UserRun.UserEdge w e sig b i j (traceWith e sig b j) (traceWith e sig b (j+1))
      (obsWith e sig b j))
    (here : Assembly.Here w e sig b (j+1) (traceWith e sig b (j+1)))
    (fam : Kill.Family (traceWith e sig b j).cpu.external)
    (data : UserAccess.OrdinaryData d.cpu)
    (reaped : VictimReapedMx w e sig i v l d s u)
    (history : Span e sig (Assembly.Slice.CheckedTick w e sig b) (j+1) (traceWith e sig b (j+1)) r f)
    (len : j+1+1 ≤ r)
    (tail : Span e sig (SysTransition.History.Step w e sig) s u r f) (later : s < r)
    (sel : SlotModel.Selected w e i f) (dk : SlotModel.DataKept u f)
    (sched : ∃ y, AtSchedule y ∧ AnswerWords i x 0 y.ram ∧ Matches y (view f))
    (frame : Frame (fun p => OutsideCall i p ∧ Inputs p) u.cpu.external f.cpu.external)
    (guarded : Span e sig (RunService.GuardedCpu w e sig) l d r f) :
    RunGuardCold.AnswerReady w e sig b (Assembly.Slice.UserResources w) i 0 r f := by
  obtain ⟨⟨_,_,_,_,visit,keepR,relSpan,sub,ticks,ie,scanSteps,cpath,machine,_,dataK,_,_,_,mem⟩,_,mx⟩ :=
    reaped
  obtain ⟨y,sch,ans,mt⟩ := sched
  have path := ie.path.trans cpath
  have dev := h.device hb src log ie mem guarded
    (frame.mono fun _ hp => let c := driver_low i hp; ⟨c.1,c.2.1⟩)
  have resD := h.resources hb src
  have mid := SlotModel.Schedule.resourceCleanup hb.1 resD.io resD.dma path
  have resU := ProcessKill.victimResources resD ie mem (Frame.refl _) machine.ready.present mid.1 mid.2
  have frR : Frame (fun p => FsRun.Records p ∧ OutsideCall i p) u.cpu.external f.cpu.external :=
    frame.mono fun _ hq => ⟨hq.2,FsRun.Records.input hq.1⟩
  have iof := victimIoDma hb.1 resD.io resD.dma path tail
  have resF : Assembly.Slice.UserResources w f := by
    apply resU.keep (resU.tables.of_present (frR.mono fun _ hq => ⟨hq.records,hq.call i⟩)
      sel.ready.present) iof
    exact frR.mono fun _ hq => ⟨hq.records,hq.call i⟩
  have readyU : Kill.stateWord u.cpu.external i = 1 :=
    (Kill.scanResult mem ie.victim (ie.order (h.family fam))).2.1
  have run : SlotModel.Schedule.stateWord f.cpu.external i = 1 :=
    (Kill.role_words (frame.mono fun _ hq => ⟨(role_call i hq).1.1,(role_call i hq).2⟩) i).1.trans
      readyU
  have curU : ramReadU32 u.cpu.external lm.currentSlotAddr = i.val.toUInt32 :=
    (Kill.scanCurrent mem).trans ie.current
  have cur : SlotModel.Schedule.current f.cpu.external = (SysTransition.slotNum i).setWidth 32 := by
    have eq : memLoad f.cpu.external 0x20d1f0 32 = memLoad u.cpu.external 0x20d1f0 32 :=
      frame.load (current_call i)
    unfold SlotModel.Schedule.current
    rw [eq,SysTransition.current_load,curU]
    exact (by decide +kernel : ∀ u : Fin 16,
      u.val.toUInt32.toBitVec = (SysTransition.slotNum u).setWidth 32) i
  have tabs := victimTableFrame path tail
  have zombie : Kill.stateWord f.cpu.external v = 3 :=
    (Kill.role_words (frame.mono fun _ hq => ⟨(role_call i hq).1.1,(role_call i hq).2⟩) v).1.trans
      (Kill.scanResult mem ie.victim (ie.order (h.family fam))).2.2.2.1
  have dead : ¬ Transport.live KernelLinkMap.pinned f v :=
    ProcessDescriptors.not_live_of_state zombie
  exact ⟨⟨j+1,_,1,here,by decide,history,len⟩,⟨j,by omega,src.user.cpu.ready.slot.user.cpl⟩,
    SlotModel.ProcessExit.atScheduleOf sch mt,⟨x,ans.transfer mt.mem⟩,cur,run,sel,
    dk.ordinary ((ie.data.trans dataK).ordinary data),
    victimConditions h.conditions sel mx tail later tabs,
    h.commons hb src log relSpan sub keepR ticks scanSteps tail resF.tables tabs sel dev.1
      (ProcessDescriptors.Fixed.pidRegistry h.issued h.history src.user.system.fixed)
      (fun q ne f => visit.others ⟨by decide,by decide⟩ ne f) dead,
    dev.2,h.peers src ie mem frame,resF⟩

end AtVictim

end Kernel.Proofs.Direct.SlotModel.ProcessKill
