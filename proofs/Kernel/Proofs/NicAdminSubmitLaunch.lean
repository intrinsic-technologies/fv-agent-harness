import Kernel.Proofs.NicAdminSubmitService
import Kernel.Proofs.EgressRunRegisters
import Kernel.Proofs.IngressBridge
import Kernel.Proofs.DmaRunPollReady
import Kernel.Proofs.NicBarControlWords

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Submit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Registry FlowCert Kernel.Proofs.Checked.Ena
open EntryRestore.Handoff (StringStep)
open scoped Service
openEnaInternals

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d x y model : PlatformState} {s a ret : Addr} {i j l k h : Nat}
  {o : StepObs} {m : Ram} {cmd : ByteArray}

omit [Kernel.Proofs.NetworkConfig] in
theorem keepConfiguration (edge : Edge e sig k x y o)
    (retired : retiredMemory e (raiseSignal (sig k) x) = some m)
    (safe : ∀ ev ∈ o.mmioWrites, ev.offset ≠ Ena.Reg.devCtl) :
    Frame NicBar.ConfigBytes m y.cpu.external := by
  obtain ⟨t,bus,rfl,rfl⟩ := retired_iff.mp edge
  have eq := Option.some.inj (retired.symm.trans bus.ram)
  subst m
  let r := raiseSignal (sig k) x
  exact EgressRun.service_config r.nic.dev (e.nicInput r.stepNum) (e.rxFrames r.stepNum) safe

theorem Fired.kept (f : Fired w e sig h cmd i b k x y o)
    (regs : NicBar.AdminRegs b.nic.cfg b.cpu.external)
    (events : NicBar.AenqRegs b.nic.cfg b.cpu.external) :
    NicBar.AdminRegs y.nic.cfg y.cpu.external ∧ NicBar.AenqRegs y.nic.cfg y.cpu.external := by
  have frame := keepConfiguration f.issued.edge f.retired (by
    rw [f.event]
    intro ev mem
    obtain rfl := List.mem_singleton.mp mem
    change Ena.Reg.aqDb ≠ Ena.Reg.devCtl
    decide)
  obtain ⟨admin,aenq⟩ := f.registers regs events
  rw [f.issued.edge.timing.2.2.1]
  exact ⟨admin.keep frame,aenq.keep frame⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem adminAway (p : Addr) (hp : DmaRun.ServiceStore p.toNat) : ¬ AdminInput p := by
  unfold DmaRun.ServiceStore DmaRun.PrepareStore DmaRun.BarStore DmaRun.ControlStore at hp
  unfold AdminInput Window
  omega

theorem Fired.earlyCapture (f : Fired w e sig h cmd i b k x y o) (idle : AdminIdle b.nic.dev)
    (head : b.nic.dev.adminHead = h) (wire : NicAdmin.wire h cmd = NicAdmin.earlyWire h)
    (regs : NicBar.AdminRegs b.nic.cfg b.cpu.external)
    (events : NicBar.AenqRegs b.nic.cfg b.cpu.external) :
    DmaRun.EarlyPoll x.nic.cfg (DmaRun.captureStep x.nic.cfg x.nic.dev (sentRam x h)).nic
      (DmaRun.captureStep x.nic.cfg x.nic.dev (sentRam x h)).ram := by
  have dev : x.nic.dev = b.nic.dev := (f.early idle).1
  have e0 : NicAdmin.Early x.nic.dev := by rw [dev]; exact idle.early
  have hx : x.nic.dev.adminHead = h := by rw [dev]; exact head
  have small : h < 3 := by rw [← hx,dev]; exact idle.head
  have free : x.nic.dev.ctrl.adminTail = none := by rw [dev]; exact idle.free
  have ar : NicBar.AdminRegs x.nic.cfg (sentRam x h) := (f.registers regs events).1
  obtain ⟨ev,_,_,_⟩ := DmaRun.poll_result f.issued.edge f.retired
  have bar : barEvents x.nic.cfg (sentRam x h) = [⟨Reg.aqDb,(h+1).toUInt32⟩] := ev.trans f.event
  have value : (h+1).toUInt32.toNat = h + 1 := Nat.mod_eq_of_lt (by omega)
  have bytes : AqBytes (sentRam x h) h (NicAdmin.earlyWire h) := by
    rw [← wire]
    exact f.wireBytes
  let s0 := beginStep x.nic.cfg x.nic.dev (sentRam x h)
  let a := setReg s0 Reg.aqDb sentinel.toNat
  have same : a.nic = x.nic.dev := (Service.Shadow.write s0 (off := Reg.aqDb) (by decide) _).1
  have kept : Frame NicBar.ControlMem (sentRam x h) a.ram :=
    NicBar.control_write s0 _ (by unfold NicBar.OtherWord; decide)
  have aregs : NicBar.AdminRegs x.nic.cfg a.ram := ar.keep (kept.mono fun _ hp => .inl hp)
  have abytes : AqBytes a.ram h (NicAdmin.earlyWire h) := by
    refine bytes.frame (by omega) (kept.mono fun _ hp => .inr (.inl ?_))
    unfold Window enaAqBase enaDmaBase at hp
    unfold Window
    omega
  have cases : handle s0 ⟨Reg.aqDb,(h+1).toUInt32⟩ = a ∨
      handle s0 ⟨Reg.aqDb,(h+1).toUInt32⟩ =
        withCtrl a {a.nic.ctrl with adminTail := some (h+1).toUInt32.toNat} := by
    simp only [handle,show (Reg.aqDb == Reg.devCtl) = false by decide,
      show (Reg.aqDb == Reg.mmioRead) = false by decide,beq_self_eq_true,
      Bool.false_eq_true,ite_false,ite_true]
    repeat' split
    all_goals first | exact .inl rfl | exact .inr rfl
  have now : DmaRun.EarlyPoll x.nic.cfg (DmaRun.captureStep x.nic.cfg x.nic.dev (sentRam x h)).nic
      (DmaRun.captureStep x.nic.cfg x.nic.dev (sentRam x h)).ram := by
    simp only [DmaRun.captureStep,bar,List.foldl_cons,List.foldl_nil]
    rcases cases with eq | eq <;> rw [eq]
    · rw [same]
      refine ⟨aregs,fun t hit => by rw [free] at hit; contradiction,e0,fun live => ?_⟩
      exact absurd free live
    · have nic : (withCtrl a {a.nic.ctrl with adminTail := some (h+1).toUInt32.toNat}).nic =
          {x.nic.dev with ctrl := {x.nic.dev.ctrl with adminTail := some (h+1)}} := by
        show {a.nic with ctrl := {a.nic.ctrl with adminTail := some (h+1).toUInt32.toNat}} = _
        rw [same,value]
      rw [nic]
      refine ⟨aregs,fun t hit => ?_,⟨e0.read,e0.tx,e0.rx,e0.tail,e0.pending,e0.pool,e0.credit,
        e0.openAQ,e0.extra,e0.fresh,e0.configured,e0.empty,e0.host⟩,
        fun _ => ⟨by change x.nic.dev.adminHead < 3; omega,?_⟩⟩
      · have eq : h + 1 = t := Option.some.inj hit
        change t = x.nic.dev.adminHead + 1
        rw [hx,eq]
      · change AqBytes a.ram x.nic.dev.adminHead (NicAdmin.earlyWire x.nic.dev.adminHead)
        rw [hx]
        exact abytes
  exact now

theorem Fired.earlyPoll (f : Fired w e sig h cmd i b k x y o) (idle : AdminIdle b.nic.dev)
    (head : b.nic.dev.adminHead = h) (wire : NicAdmin.wire h cmd = NicAdmin.earlyWire h)
    (regs : NicBar.AdminRegs b.nic.cfg b.cpu.external)
    (events : NicBar.AenqRegs b.nic.cfg b.cpu.external) :
    DmaRun.EarlyPoll y.nic.cfg y.nic.dev y.cpu.external := by
  have now := f.earlyCapture idle head wire regs events
  have dma : x.nic.cfg.dma = c6iMetalLayout.nicDma := f.issued.before.dma
  obtain ⟨ev,config,devEq,mem⟩ := DmaRun.poll_result f.issued.edge f.retired
  have bar : barEvents x.nic.cfg (sentRam x h) = [⟨Reg.aqDb,(h+1).toUInt32⟩] := ev.trans f.event
  have safe : ∀ u ∈ barEvents x.nic.cfg (sentRam x h), u.offset ≠ Reg.devCtl := by
    rw [bar]
    intro u hit
    rw [List.mem_singleton.mp hit]
    exact show Reg.aqDb ≠ Reg.devCtl by decide
  obtain ⟨_,after⟩ := now.service dma (e.nicInput x.stepNum) (e.rxFrames x.stepNum) safe
  rw [← devEq,← mem,← config] at after
  exact after

structure Launched (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (model : PlatformState) (s a ret : Addr) (h : Nat) (cmd : ByteArray)
    (i : Nat) (b : PlatformState) (j : Nat) (y : PlatformState) : Prop where
  ready : NicBar.Ready w e y
  pc : y.cpu.RIP = 0x209e16
  strings : StringStep b y
  cursor : RunMac.Cursor w e sig model j y
  hist : NicAdmin.History w e sig model j y
  before : PC.Before (traceWith e sig model) j
  span : Span e sig (RunMac.Admin e sig) i b j y
  regs : NicBar.AdminRegs y.nic.cfg y.cpu.external
  events : NicBar.AenqRegs y.nic.cfg y.cpu.external
  bytes : AqBytes y.cpu.external h (wire h cmd)
  data : Frame AdminData b.cpu.external y.cpu.external
  sent : ∃ l c d, AtBell w e s a ret h cmd b c d ∧ d.nic.dev = b.nic.dev ∧
    NicBar.AdminRegs d.nic.cfg d.cpu.external ∧ NicBar.AenqRegs d.nic.cfg d.cpu.external ∧
    RunMac.Cursor w e sig model l d ∧ Sent w e sig h cmd l d j y
  poll : DmaRun.EarlyPoll y.nic.cfg y.nic.dev y.cpu.external

theorem hostCall (out : HostEntry w e c b) (ready : NicBar.Ready w e b)
    (tail : memLoad b.cpu.external 0x62a9e0 16 = 0) :
    Call w e 0x123fd58 0x123fe20 0x2099ae 0 hostBytes b := by
  refine ⟨ready,.inl rfl,out.pc,out.sp,out.rdi,by decide,by decide,tail,by decide,out.ret.read,?_⟩
  intro n hn
  have reg : (view b).reg 7 = 0x123fe20 := out.rdi
  rw [← reg]
  exact out.command n hn

structure HostStarted (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (model : PlatformState) (i : Nat) (b : PlatformState) (j : Nat) (y : PlatformState) : Prop
    extends Launched w e sig model 0x123fd58 0x123fe20 0x2099ae 0 hostBytes i b j y where
  host : HostData y.cpu.external
  rearmed : Service.Shadow.Rearmed y.nic.cfg y.nic.dev y.cpu.external
  effect : ∃ k, j = k+1 ∧
    y.nic.dev = afterHost waitingHost (e.nicInput (traceWith e sig model k).stepNum)

end Kernel.Proofs.Direct.NicAdmin.Submit
