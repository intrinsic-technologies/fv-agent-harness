import Kernel.Proofs.ProcessRunKillReply
import Kernel.Proofs.ProcessRunExecService
import Kernel.Proofs.RunGuardAnswerPick
import Kernel.Proofs.ProcessDescriptorsPid

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessKill
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall PidStep ScheduledAnswer
  AnswerAt Origin GuardBytes OutsideCall slotNum)
open Kernel.Proofs.Direct.SlotModel.Schedule (modeAddr mode_nat mode_inside HeldBytes)
open Kernel.Proofs.Direct.KeyHandoff (GuardCheck)
open Direct.Schedule (procTF OutsideTF procTF_nat)
open Direct.RunService (DriverWord)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option pp.structureInstances false

def Rejected (s : TraceStates) (k : Nat) (r : Addr) (cost : Nat) : Prop :=
  (BadSignal (s k).cpu.GPR[6] ∧ r = einval ∧ cost = 224) ∨
  ((s k).cpu.GPR[6] = 9 ∧ BadPid (s k).cpu.GPR[7] ∧ r = esrch ∧ cost = 224) ∨
  ((s k).cpu.GPR[6] = 0 ∧ BadPid (s k).cpu.GPR[7] ∧ r = esrch ∧ cost = 227)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j l n : Nat}
  {b d : PlatformState} {i : Fin 16} {ip r : Addr} {s : TraceStates} {x y z : View}

omit [Kernel.Proofs.NetworkConfig] in
theorem Rejected.value {cost : Nat} (h : Rejected s j r cost) : r = einval ∨ r = esrch := by
  rcases h with ⟨_,rfl,_⟩ | ⟨_,_,rfl,_⟩ | ⟨_,_,rfl,_⟩
  · exact .inl rfl
  · exact .inr rfl
  · exact .inr rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem Rejected.bound {cost : Nat} (h : Rejected s j r cost) : 224 ≤ cost := by
  rcases h with ⟨_,_,rfl⟩ | ⟨_,_,_,rfl⟩ | ⟨_,_,_,rfl⟩ <;> decide

theorem kill_answer (o : Origin s j i ip x) (nr : regRax (s j).cpu = 26) {cost : Nat}
    (h : Rejected s j r cost) :
    SysTransition.History.Safe.Proof cost x (KillAnswer i x r) := by
  have r6 : x.regs[6] = (s j).cpu.GPR[6] := by
    rw [o.regs,Direct.SysTransition.savedRegs_get _ _ 6 (by decide)]
    simp
  have r7 : x.regs[7] = (s j).cpu.GPR[7] := by
    rw [o.regs,Direct.SysTransition.savedRegs_get _ _ 7 (by decide)]
    simp
  rcases h with ⟨bad,rfl,rfl⟩ | ⟨nine,bad,rfl,rfl⟩ | ⟨zero,bad,rfl,rfl⟩
  · exact kill_answer_signal o nr (by rw [r6]; exact bad)
  · exact kill_answer_pid9 o nr (r6.trans nine) (by rw [r7]; exact bad)
  · exact kill_answer_pid0 o nr (r6.trans zero) (by rw [r7]; exact bad)

theorem KillAnswer.serviced (h : KillAnswer i x r y) (o : Origin s j i ip x) (mt : Matches y z) :
    AnswerAt s j i x r z := by
  refine ⟨⟨mt.pc.trans h.pc,by rw [mt.regs,h.sp],by rw [mt.regs,h.tf],?_⟩,
    h.words.transfer mt.mem,?_⟩
  · exact (mt.mem.load SysTransition.retInside).trans h.ret
  · exact o.guards.trans ((h.frame.mono fun _ hp => guard_outside_kill hp i).trans
      (mt.mem.mono fun _ hp => hp.input))

structure KillVisit (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j n : Nat) (i : Fin 16) (ip r : Addr) (l : Nat) (d : PlatformState) :
    Prop where
  issued : IssuedCall w e sig b j i n ip
  number : regRax (traceWith e sig b j).cpu = 26
  length : j + 225 ≤ l
  covered : CoveredPrefix e sig b l
  state : traceWith e sig b l = d
  history : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) l d
  result : ScheduledAnswer w e (traceWith e sig b) j i r d
  conditions : UserRun.Conditions w sig l d
  frame : Frame (fun p => outsideKill i p ∧ Inputs p) (traceWith e sig b j).cpu.external d.cpu.external
  reads : ∀ t, Frame (UserState.Reads t) (traceWith e sig b (j+1)).cpu.external d.cpu.external

namespace KillVisit
variable (v : KillVisit w e sig b j n i ip r l d)
include v

theorem runnable : field d i lm.procStateOff = 1 :=
  (v.result.state i).trans v.issued.start.origin.runnable

theorem currentWord : Schedule.current d.cpu.external = (slotNum i).setWidth 32 := by
  have cur : ramReadU32 d.cpu.external lm.currentSlotAddr = i.val.toUInt32 :=
    (SysTransition.same_current v.result.answer.guards).trans v.issued.start.origin.current
  rw [Schedule.current,SysTransition.current_load,cur]
  exact (by decide +kernel : ∀ u : Fin 16,
    u.val.toUInt32.toBitVec = (slotNum u).setWidth 32) i

theorem driver : Frame DriverWord (traceWith e sig b (j+1)).cpu.external d.cpu.external := by
  intro p hp
  have inp := hp.input
  refine (v.frame p ⟨?_,inp⟩).trans (v.issued.call.frame p inp).symm
  have rg := hp.range
  unfold outsideKill OutsideCall OutsideTF Window
  rw [procTF_nat]
  omega

theorem commons (hb : Booted pin w e b)
    (src : Assembly.User w e sig b j (traceWith e sig b j) i)
    (chk : UserRun.Checked w e sig b j (traceWith e sig b j) i)
    (reg : RunService.Registration e sig b j (traceWith e sig b j)) :
    Assembly.Commons w e sig b l d ∧ RunService.Registration e sig b l d := by
  obtain ⟨svc,tables,roles,channels,files,bal,ends,_⟩ :=
    SlotModel.ProcessRun.exec_interval v.issued hb src chk reg v.history
  exact ⟨⟨roles,channels,files,bal,ends,tables,v.result.selected.memory,
    svc.finish (v.driver.mono fun _ hp => .inl hp),
    ProcessDescriptors.Fixed.pidRegistry v.issued v.history src.system.fixed⟩,svc.registration⟩

theorem owner : Schedule.owner d.cpu.external = Schedule.owner (traceWith e sig b j).cpu.external := by
  apply v.frame.load (n := 32)
  refine ⟨fpuOwner.1,fpuOwner.2.1,?_⟩
  intro p lo hi
  refine ⟨?_,(fpuOwner.2.2 p lo hi).input⟩
  unfold outsideKill OutsideCall OutsideTF Window
  rw [procTF_nat]
  simp only [BitVec.reduceToNat] at lo hi
  omega

theorem controlWord (u : Fin 16) (off : Nat) (word : off = 728 ∨ off = 736) :
    memLoad d.cpu.external (fieldAddr u off) 64 =
      memLoad (traceWith e sig b j).cpu.external (fieldAddr u off) 64 := by
  have area := field_workspace u (off := off) (n := 8) (by omega)
  apply v.frame.load
  refine ⟨area.1,area.2.1,?_⟩
  intro p lo hi
  have tf := procTF_nat i
  have iu := u.isLt
  rw [field_nat u (by omega : off ≤ 912)] at lo hi
  refine ⟨?_,Workspace.input (.inl ⟨by omega,by omega⟩)⟩
  unfold outsideKill OutsideCall OutsideTF Window
  omega

theorem image (u : Fin 16) :
    Frame (FxState.Save.region u) (traceWith e sig b j).cpu.external d.cpu.external := by
  apply v.frame.mono
  intro p hp
  have rb := FxState.Save.region_bounds u hp
  refine ⟨?_,Workspace.input (.inl ⟨by omega,by omega⟩)⟩
  have tf := procTF_nat i
  have slot := FxState.slot_nat u
  have iu := u.isLt
  unfold FxState.Save.region Window at hp
  unfold outsideKill OutsideCall OutsideTF Window
  omega

theorem held (u : Fin 16) (ne : u ≠ i) :
    Frame (HeldBytes u) (traceWith e sig b j).cpu.external d.cpu.external := by
  apply v.frame.mono
  intro p hp
  refine ⟨?_,hp.input⟩
  have diff : u.val ≠ i.val := fun eq => ne (Fin.ext eq)
  have tfi := procTF_nat i
  have tfu := procTF_nat u
  have iu := u.isLt
  unfold HeldBytes BootPT.area Window at hp
  unfold outsideKill OutsideCall OutsideTF Window
  omega

theorem modeWord :
    memLoad d.cpu.external (modeAddr i) 32 =
      memLoad (traceWith e sig b j).cpu.external (modeAddr i) 32 := by
  apply v.frame.load (n := 32) (a := modeAddr i)
  refine ⟨(mode_inside i).1,(mode_inside i).2.1,?_⟩
  intro p lo hi
  refine ⟨?_,((mode_inside i).2.2 p lo hi).input⟩
  unfold outsideKill OutsideCall OutsideTF Window
  rw [procTF_nat]
  rw [mode_nat] at lo hi
  omega

theorem peers (h : Assembly.Slice.PeerState i (traceWith e sig b j)) :
    Assembly.Slice.PeerState i d := by
  refine h.transfer (v.owner.trans h.owned) (v.modeWord.trans h.mode) ?_
    (fun u ne => ⟨v.held u ne,v.image u,v.controlWord u⟩)
  refine ⟨(v.controlWord i 728 (.inl rfl)).trans h.active.root,?_,
    h.active.fx.frame (v.image i)⟩
  rw [v.controlWord i 736 (.inr rfl)]
  exact h.active.fsLow

theorem records :
    Frame (fun q => FsRun.Records q ∧ OutsideCall i q)
      (traceWith e sig b j).cpu.external d.cpu.external := by
  apply v.frame.mono
  intro q hq
  refine ⟨⟨hq.2,fun win => ?_⟩,hq.1.input⟩
  have rr := hq.1
  unfold FsRun.Records at rr
  unfold Window at win
  omega

end KillVisit

structure KillPick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j n : Nat) (i : Fin 16) (ip r : Addr) (cost k : Nat) (x : PlatformState) :
    Prop where
  entry : Assembly.Here w e sig b (j+1) (traceWith e sig b (j+1))
  caller : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i
  history : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k x
  length : j+1+cost ≤ k
  visit : KillVisit w e sig b j n i ip r k x
  common : Assembly.Commons w e sig b k x
  registered : RunService.Registration e sig b k x
  peers : Assembly.Slice.PeerState i x

theorem KillPick.resources {cost k : Nat} {x : PlatformState}
    (p : KillPick w e sig b j n i ip r cost k x) : Assembly.Slice.UserResources w x := by
  have fr := p.visit.records
  have h := p.caller.resources
  have hb := p.entry.boot
  have start := BootLayout.resourceIssued h.io h.dma p.visit.issued
  apply h.keep (h.tables.of_present (fr.mono fun _ hq => ⟨hq.records,hq.call i⟩)
    p.visit.result.selected.ready.present) (BootLayout.resourcePidSpan hb.1 start.1 start.2 p.visit.history)
  exact fr.mono fun _ hq => ⟨hq.records,hq.call i⟩

theorem KillPick.answer {cost k : Nat} {x : PlatformState}
    (p : KillPick w e sig b j n i ip r cost k x) (positive : 0 < cost) :
    RunGuardCold.AnswerReady w e sig b (Assembly.Slice.UserResources w) i r k x := by
  have ticks := p.history.map (Q := Assembly.Slice.CheckedTick w e sig b) fun _ _ _ _ _ hit =>
    ⟨hit.tick b,GuardCheck.pid hit⟩
  refine ⟨⟨j+1,_,cost,p.entry,positive,ticks,p.length⟩,
    ⟨j,by have := p.length; omega,p.caller.user.cpu.ready.slot.user.cpl⟩,
    p.visit.result.answer.toAtSchedule,⟨_,p.visit.result.answer.words⟩,p.visit.currentWord,?_,
    p.visit.result.selected,p.visit.result.data,p.visit.conditions,p.common,p.registered,p.peers,
    p.resources⟩
  exact (field_load x i (off := 688) (by decide)).trans
    (congrArg UInt32.toBitVec p.visit.runnable)

end Kernel.Proofs.Direct.SlotModel.ProcessKill
