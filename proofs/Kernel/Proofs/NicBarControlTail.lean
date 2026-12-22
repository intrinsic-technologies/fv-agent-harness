import Kernel.Proofs.NicBarControlMem
import Kernel.Proofs.EgressRunBar
import Kernel.Proofs.DmaRunAsyncFrame
import Kernel.Proofs.NicBarEventTrace

namespace Kernel.Proofs.Direct.NicBar
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Guarantees
open Kernel.Spec.Platform Kernel.Spec.Execution
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxHeartbeats 350000

variable {cfg : Ena.Config} {m : Ram} {s t : Kernel.Proofs.Checked.Ena.Step cfg m} {x y : PlatformState} {o : StepObs}
  {e : PlatformEnv} {h : Nat} {up : Bool}

structure ControlTail (s : Kernel.Proofs.Checked.Ena.Step cfg m) (y : PlatformState) (o : StepObs) : Prop where
  cfg : y.nic.cfg = cfg
  dev : DmaRun.RxFrame s.nic y.nic.dev
  frame : Frame ControlMem s.ram y.cpu.external
  log : Dma.aenqWrites o.deviceJournal = Dma.aenqWrites s.journal
  tx : o.txFrames = []
  armed : Service.Shadow.Rearmed y.nic.cfg y.nic.dev y.cpu.external
  programmed : RxPost.Programmed s.nic → RxPost.Programmed y.nic.dev

private theorem repair_keeps (s : Kernel.Proofs.Checked.Ena.Step cfg m) :
    Frame ControlMem s.ram ([Reg.ver,Reg.ctrlVer,Reg.caps,Reg.devSts,Reg.acqTail].foldl Service.Shadow.repair s).ram := by
  let v := Service.Shadow.repair s Reg.ver
  let c := Service.Shadow.repair v Reg.ctrlVer
  let a := Service.Shadow.repair c Reg.caps
  let b := Service.Shadow.repair a Reg.devSts
  have ver := control_repair s (off := Reg.ver) (by unfold OtherWord; decide)
  have ctrl := control_repair v (off := Reg.ctrlVer) (by unfold OtherWord; decide)
  have caps := control_repair c (off := Reg.caps) (by unfold OtherWord; decide)
  have sts := control_repair a (off := Reg.devSts) (by unfold OtherWord; decide)
  have tail := control_repair b (off := Reg.acqTail) (by unfold OtherWord; decide)
  exact ver.trans (ctrl.trans (caps.trans (sts.trans tail)))

private theorem io_tail (cfg : Ena.Config) (d : Ena.Device) (m : Ram) (i : Ena.Input)
    (dma : cfg.dma = c6iMetalLayout.nicDma) :
    let a := serviceControl ((barEvents cfg m).foldl handle (beginStep cfg d m)) i
    let io := applyBar0Writes cfg d m i
    a.nic.ctrl.txTail = none → a.nic.ctrl.txPending = [] →
    DmaRun.RxCqTarget a.nic →
    DmaRun.RxFrame a.nic io.nic ∧ Frame ControlMem a.ram io.ram ∧
      Dma.aenqWrites io.journal = Dma.aenqWrites a.journal ∧ io.txFrames = [] ∧
      io.nic = (finishRx a i).nic := by
  intro a io tail pending layout
  let rx := finishRx a i
  let offs := [Reg.ver,Reg.ctrlVer,Reg.caps,Reg.devSts,Reg.acqTail]
  let r := offs.foldl Service.Shadow.repair rx
  have finish := DmaRun.finish_receive a i
  have fixed := DmaRun.repaired rx offs
  have same : r.nic = rx.nic := fixed.1
  have after : DmaRun.RxFrame a.nic r.nic := by rw [same]; exact finish.dev
  have tx : r.nic.ctrl.txTail = none :=
    (congrArg (fun z => z.ctrl.txTail) after.same).trans tail
  have empty : r.nic.ctrl.txPending = [] :=
    (congrArg (fun z => z.ctrl.txPending) after.same).trans pending
  have unchanged : serviceTx r i = r := by
    simp only [serviceTx,tx,completeTx,empty]
  change DmaRun.RxFrame a.nic (serviceTx r i).nic ∧ Frame ControlMem a.ram (serviceTx r i).ram ∧
    Dma.aenqWrites (serviceTx r i).journal = Dma.aenqWrites a.journal ∧
    (serviceTx r i).txFrames.reverse = [] ∧ (serviceTx r i).nic = rx.nic
  rw [unchanged]
  have frames : r.txFrames = [] := EgressRun.prepare_frames cfg d m i (barEvents cfg m)
  exact ⟨after,(control_finish a i dma layout).trans (repair_keeps rx),
    fixed.2.2.1.trans finish.log.event,by rw [frames,List.reverse_nil],same⟩

theorem control_tail (step : Kernel.Proofs.Checked.Platform.step e x = .next y o)
    (retired : retiredMemory e x = some m) (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma) :
    let a := serviceControl (o.mmioWrites.foldl handle (beginStep x.nic.cfg x.nic.dev m))
      (e.nicInput x.stepNum)
    a.nic.ctrl.txTail = none → a.nic.ctrl.txPending = [] →
    (RxPost.Programmed a.nic ∨ (a.nic.ctrl.rxPool = [] ∧ a.nic.ctrl.pendingRx = none)) →
    ControlTail a y o := by
  obtain ⟨cpu,bus,rfl,rfl⟩ := retired_iff.mp step
  have eq := Option.some.inj (retired.symm.trans bus.ram)
  subst m
  intro a tx pending safe
  let i := e.nicInput x.stepNum
  let f := e.rxFrames x.stepNum
  let io := applyBar0Writes x.nic.cfg x.nic.dev cpu.external.ram i
  have layout : DmaRun.RxCqTarget a.nic := by
    intro c q hc hq
    rcases safe with prog | ⟨_,none⟩
    · exact prog.queue q hq
    · rw [none] at hc
      contradiction
  obtain ⟨dev,frame,log,silent,same⟩ :=
    io_tail x.nic.cfg x.nic.dev cpu.external.ram i dma tx pending layout
  have keep (prog : RxPost.Programmed a.nic) : RxPost.Programmed io.nic := by
    rw [same]
    exact prog.finish a i
  have targets : RxPost.Targets x.nic.cfg io.nic := by
    rcases safe with prog | ⟨pool,empty⟩
    · exact (keep prog).targets dma
    · apply RxPost.Targets.empty
      rw [same]
      change (finishRx a i).nic.ctrl.rxPool = []
      simp only [finishRx,empty,pool]
  have out := DmaRun.async_frame x.nic.cfg io.nic io.ram f i
  have journal := DmaRun.async_logs x.nic.cfg io.nic io.ram f i io.journal
  exact ⟨rfl,dev.trans out,frame.trans (control_async io.nic io.ram f i dma targets),
    journal.event.trans log,silent,Service.rearmed e x cpu,
    fun prog => (keep prog).async x.nic.cfg io.ram f i⟩

theorem ControlTail.ring (tail : ControlTail t y o) (ring : EventRing t.nic t.ram h up) :
    EventRing y.nic.dev y.cpu.external h up :=
  ring.transport (congrArg (fun z => z.ctrl.produced) tail.dev.same)
    (congrArg (fun z => z.ctrl.credits) tail.dev.same)
    (congrArg (fun z => z.ctrl.pendingEvents) tail.dev.same)
    (congrArg (fun z => z.ctrl.link) tail.dev.same)
    (tail.frame.mono fun _ hit => .inr (.inr hit))

theorem ControlTail.aenq (tail : ControlTail t y o) (regs : AenqRegs cfg t.ram) :
    AenqRegs y.nic.cfg y.cpu.external := by
  rw [tail.cfg]
  exact regs.keep (tail.frame.mono fun _ => Or.inl)

theorem ControlTail.trace (tail : ControlTail t y o) (edge : EventEdge s t)
    (start : Dma.aenqWrites s.journal = [])
    (before : s.nic.ctrl.produced = x.nic.dev.ctrl.produced)
    (beforeLink : s.nic.ctrl.link = x.nic.dev.ctrl.link)
    (beforeFrame : Frame EventPage x.cpu.external s.ram) : EventTrace x y o :=
  edge.trace start before beforeLink beforeFrame
    (congrArg (fun z => z.ctrl.produced) tail.dev.same)
    (congrArg (fun z => z.ctrl.link) tail.dev.same)
    (tail.frame.mono fun _ hit => .inr (.inr hit)) tail.log

end Kernel.Proofs.Direct.NicBar
