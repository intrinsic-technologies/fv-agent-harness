import Kernel.Proofs.DmaRunAcqStep
import Kernel.Proofs.NicAdminService

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open NicAdmin (AqBytes earlyWire)
open NicBar (readPhase adminPhase eventSuffix)
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {cfg : Ena.Config} {m n : Ram} {d : Ena.Device} {s : Kernel.Proofs.Checked.Ena.Step cfg m}

structure EarlyPoll (cfg : Ena.Config) (d : Ena.Device) (m : Ram) : Prop where
  admin : NicBar.AdminRegs cfg m
  single : SingleAdmin d
  early : NicAdmin.Early d
  pending : d.ctrl.adminTail ≠ none →
    d.adminHead < 3 ∧ AqBytes m d.adminHead (earlyWire d.adminHead)

theorem EarlyPoll.frame (p : EarlyPoll cfg d m) (inputs : Frame InputByte m n)
    (regs : Frame NicBar.ConfigBytes m n) : EarlyPoll cfg d n := by
  refine ⟨p.admin.keep regs,p.single,p.early,?_⟩
  intro live
  obtain ⟨bound,bytes⟩ := p.pending live
  exact ⟨bound,bytes.frame (by omega) (inputs.mono fun _ hp => .inl hp)⟩

private theorem EarlyPoll.dispatch (p : EarlyPoll cfg s.nic s.ram)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (i : Ena.Input) :
    let t := adminPhase s i
    NicAdmin.Early t.nic ∧ (t.nic.ctrl.adminTail ≠ none → t = s) := by
  dsimp only [adminPhase]
  split
  · rename_i tail live
    split
    · obtain ⟨small,bytes⟩ := p.pending (by simp [live])
      let a := withCtrl s {s.nic.ctrl with adminTail := none}
      have pre := p.early
      have e : NicAdmin.Early a.nic :=
        ⟨pre.read,pre.tx,pre.rx,pre.tail,pre.pending,pre.pool,pre.credit,pre.openAQ,
          pre.extra,pre.fresh,pre.configured,pre.empty,pre.host⟩
      have next := p.single tail live
      have command : NicAdmin.Early (adminNotify i a tail).nic := by
        rw [next]
        exact (NicAdmin.Early.notify (s := a) dma p.admin e small bytes i).early
      refine ⟨command,?_⟩
      intro pending
      exfalso
      apply pending
      have bound : a.nic.adminHead < 13 := Nat.lt_trans small (by decide)
      rcases notify_header dma i a tail bound p.admin next with same | ⟨_,_,reply⟩
      · change (adminNotify i a tail).nic.ctrl.adminTail = none
        rw [same]
        rfl
      · exact reply.tail
    · exact ⟨p.early,fun _ => rfl⟩
  · exact ⟨p.early,fun _ => rfl⟩

theorem EarlyPoll.control (p : EarlyPoll cfg s.nic s.ram)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (i : Ena.Input) :
    ControlTargets s i ∧ EarlyPoll cfg (serviceControl s i).nic s.ram := by
  let t := adminPhase s i
  obtain ⟨early,same⟩ := p.dispatch dma i
  have read : readPhase s i = s := by simp only [readPhase,p.early.read]
  have silent : eventSuffix t i = t := by
    rw [eventSuffix,NicBar.offerEvent_disabled _ _ (.inr early.configured)]
    simp only [NicBar.sendEvent,early.empty,t]
  have admin : AcqTarget s := .inr ⟨p.admin.acq,by rw [p.admin.acqCaps]⟩
  have target : AenqTarget t := .inr ⟨early.empty,.inr early.configured⟩
  refine ⟨⟨.inl p.early.read,by rw [read]; exact admin,by rw [read]; exact target⟩,?_⟩
  rw [NicBar.control_split,read,silent]
  refine ⟨p.admin,?_,early,?_⟩
  · intro tail hit
    have eq : t = s := same (by rw [hit]; intro h; contradiction)
    rw [eq] at hit ⊢
    exact p.single tail hit
  · intro live
    have eq : t = s := same live
    rw [eq] at live ⊢
    exact p.pending live

theorem poll_frames (dma : cfg.dma = c6iMetalLayout.nicDma) (i : Ena.Input) (f : Option ByteArray)
    (safe : ∀ u ∈ barEvents cfg m, u.offset ≠ Reg.devCtl)
    (targets : ServiceTargets cfg d m i) :
    let s := captureStep cfg d m
    let io := applyBar0Writes cfg d m i
    let z := deliverAsyncRx cfg io.nic io.ram f i
    Frame InputByte s.ram z.ram ∧ Frame NicBar.ConfigBytes s.ram z.ram := by
  exact ⟨fun a hit => ((service_inputs dma targets f).2 a hit).trans
      ((capture_inputs cfg d m).2 a hit).symm,
    fun a hit => (EgressRun.service_config d i f safe a hit).trans
      (EgressRun.capture_config d safe a hit).symm⟩

theorem EarlyPoll.service (p : EarlyPoll cfg (captureStep cfg d m).nic (captureStep cfg d m).ram)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (i : Ena.Input) (f : Option ByteArray)
    (safe : ∀ u ∈ barEvents cfg m, u.offset ≠ Reg.devCtl) :
    let io := applyBar0Writes cfg d m i
    let z := deliverAsyncRx cfg io.nic io.ram f i
    ServiceTargets cfg d m i ∧ EarlyPoll cfg z.nic z.ram := by
  let ctl := serviceControl (captureStep cfg d m) i
  let pre := prepareService cfg d m i (barEvents cfg m)
  let io := applyBar0Writes cfg d m i
  obtain ⟨control,after⟩ := p.control dma i
  have early : NicAdmin.Early ctl.nic := after.early
  have tx : TxGeometry ctl.nic := by
    refine ⟨?_,fun _ ne => (ne early.pending).elim⟩
    simp [early.tx]
  have targets := ServiceTargets.ofControl dma control tx (.empty early.pool early.rx)
  have fixed : pre.nic = ctl.nic := by
    have idle : finishRx ctl i = ctl := by
      simp only [finishRx,early.rx]
      cases ctl.nic.ctrl.pendingRx <;> rfl
    exact (repaired (finishRx ctl i) [Reg.ver,Reg.ctrlVer,Reg.caps,Reg.devSts,Reg.acqTail]).1.trans
      (congrArg Kernel.Proofs.Checked.Ena.Step.nic idle)
  have quiet : io.nic = ctl.nic := by
    have off : pre.nic.ctrl.txTail = none := by rw [fixed,early.tail]
    have done : pre.nic.ctrl.txPending = [] := by rw [fixed,early.pending]
    change (serviceTx pre i).nic = ctl.nic
    simp only [serviceTx,off,completeTx,done]
    exact fixed
  have last : (deliverAsyncRx cfg io.nic io.ram f i).nic = ctl.nic := by
    have e : NicAdmin.Early io.nic := quiet.symm ▸ early
    rw [e.deliver]
    exact quiet
  obtain ⟨inputs,regs⟩ := poll_frames dma i f safe targets
  refine ⟨targets,?_⟩
  change EarlyPoll cfg (deliverAsyncRx cfg io.nic io.ram f i).nic _
  rw [last]
  exact after.frame inputs regs

end Kernel.Proofs.Direct.DmaRun
