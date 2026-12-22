import Kernel.Proofs.DmaRunPollEarly
import Kernel.Proofs.DmaRunTxStable
import Kernel.Proofs.RunServiceControlSafe

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {cfg : Ena.Config} {m n : Ram} {d z : Ena.Device} {s : Kernel.Proofs.Checked.Ena.Step cfg m}

structure LivePoll (cfg : Ena.Config) (d : Ena.Device) (m : Ram) : Prop where
  single : SingleAdmin d
  program : RunService.Programmed cfg d m
  rx : RxPost.Programmed d
  ids : RunService.RxId d

theorem LivePoll.frame (p : LivePoll cfg d m) (inputs : Frame InputByte m n)
    (regs : Frame NicBar.ConfigBytes m n) : LivePoll cfg d n :=
  ⟨p.single,p.program.frame regs (fun _ => inputs.mono fun _ hp => .inl hp),p.rx,p.ids⟩

theorem LivePoll.control (p : LivePoll cfg s.nic s.ram) (i : Ena.Input) :
    ControlTargets s i ∧ LivePoll cfg (serviceControl s i).nic s.ram := by
  have check := p.program.control (s := s) p.ids i
  have post := check.post
  refine ⟨check.targets,?_,⟨p.program.admin,p.program.aenq,check.programmedTx,
    post.effect.read.trans p.program.read,post.command p.program.command⟩,
    p.rx.keep post.effect.pool post.effect.queue,?_⟩
  · intro tail hit
    obtain ⟨eq,head⟩ := post.same (by rw [hit]; intro h; contradiction)
    rw [head]
    exact p.single tail (eq.symm.trans hit)
  · exact fun q hq => p.ids q (post.effect.queue.symm.trans hq)

private theorem ids_rx (ids : RunService.RxId d) (frame : RxFrame d z)
    (absent : d.rx = none → z.rx = none) : RunService.RxId z := by
  intro q hq
  cases old : d.rx with
  | none =>
    rw [absent old] at hq
    contradiction
  | some q₀ =>
    obtain ⟨head,eq⟩ := frame.queue q₀ old
    rw [Option.some.inj (hq.symm.trans eq)]
    exact ids q₀ old

private theorem LivePoll.suffix (i : Ena.Input) (f : Option ByteArray)
    (p : LivePoll cfg (serviceControl (captureStep cfg d m) i).nic (captureStep cfg d m).ram)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (targets : ServiceTargets cfg d m i) :
    let io := applyBar0Writes cfg d m i
    let out := deliverAsyncRx cfg io.nic io.ram f i
    LivePoll cfg out.nic (captureStep cfg d m).ram := by
  let ctl := serviceControl (captureStep cfg d m) i
  let pre := prepareService cfg d m i (barEvents cfg m)
  let io := applyBar0Writes cfg d m i
  let out := deliverAsyncRx cfg io.nic io.ram f i
  have same : adminView out.nic = adminView ctl.nic := (acq_suffix cfg d m i f dma targets).1
  have repair : pre.nic = (finishRx ctl i).nic :=
    (repaired (finishRx ctl i) [Reg.ver,Reg.ctrlVer,Reg.caps,Reg.devSts,Reg.acqTail]).1
  have finish := (finish_receive ctl i).dev
  have sent := tx_stable pre dma i
  have endRx := async_frame cfg io.nic io.ram f i
  have tx : EgressRun.TxProgrammed io.nic := EgressRun.TxProgrammed.io p.program.tx
  refine ⟨p.single.view same,
    ⟨p.program.admin,p.program.aenq,tx.async cfg io.ram f i,?_,?_⟩,?_,?_⟩
  · have a : out.nic.ctrl.readRequest = io.nic.ctrl.readRequest :=
      congrArg (fun a => a.ctrl.readRequest) endRx.same
    have b : io.nic.ctrl.readRequest = pre.nic.ctrl.readRequest :=
      congrArg (fun a => a.ctrl.readRequest) sent
    rw [a,b,repair]
    exact (congrArg (fun a => a.ctrl.readRequest) finish.same).trans p.program.read
  · intro tail hit
    have door : out.nic.ctrl.adminTail = ctl.nic.ctrl.adminTail :=
      congrArg (fun a => a.ctrl.adminTail) same
    have head := congrArg Ena.Device.adminHead same
    change out.nic.adminHead = ctl.nic.adminHead at head
    rw [head]
    exact p.program.command tail (door.symm.trans hit)
  · have ready : RxPost.Programmed pre.nic := by
      rw [repair]
      exact RxPost.Programmed.finish ctl p.rx i
    have active : RxPost.Programmed io.nic := rx_transmit pre i ready
    exact active.async cfg io.ram f i
  · apply ids_rx _ endRx (RunService.async cfg io.nic io.ram f i).absent
    have queue := congrArg Ena.Device.rx sent
    change io.nic.rx = pre.nic.rx at queue
    rw [repair] at queue
    have ids : RunService.RxId (finishRx ctl i).nic := by
      apply ids_rx p.ids finish
      intro empty
      change ctl.nic.rx = none at empty
      have idle : finishRx ctl i = ctl := by
        simp only [finishRx,empty]
        cases ctl.nic.ctrl.pendingRx <;> rfl
      rw [idle]
      exact empty
    exact fun q hq => ids q (queue.symm.trans hq)

theorem LivePoll.service (p : LivePoll cfg (captureStep cfg d m).nic (captureStep cfg d m).ram)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (i : Ena.Input) (f : Option ByteArray)
    (safe : ∀ u ∈ barEvents cfg m, u.offset ≠ Reg.devCtl) :
    let io := applyBar0Writes cfg d m i
    let out := deliverAsyncRx cfg io.nic io.ram f i
    ServiceTargets cfg d m i ∧ LivePoll cfg out.nic out.ram := by
  obtain ⟨control,after⟩ := p.control i
  have targets := ServiceTargets.ofControl dma control after.program.tx.geometry after.rx
  obtain ⟨inputs,regs⟩ := poll_frames dma i f safe targets
  exact ⟨targets,(LivePoll.suffix i f after dma targets).frame inputs regs⟩

end Kernel.Proofs.Direct.DmaRun
