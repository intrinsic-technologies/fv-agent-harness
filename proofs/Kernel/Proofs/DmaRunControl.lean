import Kernel.Proofs.DmaRunNotify
import Kernel.Proofs.ServiceTailRepair

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open scoped Service
open Service.Shadow (Rearmed repair)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {s t : Kernel.Proofs.Checked.Ena.Step cfg m} {d x y z : Ena.Device}
  {i : Ena.Input} {ws vs : List DmaWrite}

theorem Returned.frame (r : Returned cfg d m i x ws)
    (head : y.adminHead = x.adminHead) (tail : y.ctrl.adminTail = x.ctrl.adminTail)
    (eq : Dma.otherWrites vs = Dma.otherWrites ws) : Returned cfg d m i y vs := by
  unfold Returned
  rw [eq,head,tail]
  exact r

theorem EventStep.before (r : EventStep x z i ws) (h : EventHeld d x) :
    EventStep d z i ws := by
  refine ⟨r.credits.trans h.credits,?_⟩
  rw [← h.pending,← h.produced,← h.link]
  exact r.result

structure Control (cfg : Ena.Config) (d : Ena.Device) (m : Ram) (i : Ena.Input)
    (z : Ena.Device) (ws : List DmaWrite) : Prop where
  reply : Returned cfg d m i z ws
  event : EventStep d z i ws
  disabled : z.ctrl.disabled = d.ctrl.disabled
  groups : z.ctrl.groups = d.ctrl.groups

theorem Control.frame (r : Control cfg d m i x ws)
    (head : y.adminHead = x.adminHead) (tail : y.ctrl.adminTail = x.ctrl.adminTail)
    (h : EventHeld x y) (other : Dma.otherWrites vs = Dma.otherWrites ws)
    (ev : Dma.aenqWrites vs = Dma.aenqWrites ws) : Control cfg d m i y vs := by
  refine ⟨r.reply.frame head tail other,⟨h.credits.trans r.event.credits,?_⟩,
    h.disabled.trans r.disabled,h.groups.trans r.groups⟩
  rw [h.pending,h.produced,h.link,ev]
  exact r.event.result

theorem Control.rx (r : Control cfg d m i x ws) (h : RxFrame x y) (log : SameLogs ws vs) :
    Control cfg d m i y vs := by
  have head := congrArg Ena.Device.adminHead h.same
  have tail := congrArg (fun d => d.ctrl.adminTail) h.same
  exact ⟨r.reply.frame head tail log.other,
    r.event.frame h log.event,
    (congrArg (fun d => d.ctrl.disabled) h.same).trans r.disabled,
    (congrArg (fun d => d.ctrl.groups) h.same).trans r.groups⟩

structure Prepared (d : Ena.Device) (i : Ena.Input) (s : Kernel.Proofs.Checked.Ena.Step cfg m) : Prop where
  held : TxHeld d s.nic
  stopped : (d.ctrl.txSqDestroyed = true → d.ctrl.txTail = none) →
    s.nic.ctrl.txSqDestroyed = true → s.nic.ctrl.txTail = none
  tx : s.txFrames = []
  noTx : Dma.txCompletionWrites s.journal = []
  control : Control cfg d m i s.nic s.journal

private theorem exclude {p : Nat} {xs : List Nat} (h : Burst s t (.aenq p) xs) :
    Dma.otherWrites t.journal = Dma.otherWrites s.journal ∧
    Dma.txCompletionWrites t.journal = Dma.txCompletionWrites s.journal := by
  obtain ⟨vs,eq,_,tag⟩ := h
  have none (f : DmaWrite → Bool) (miss : ∀ w ∈ vs, f w ≠ true) :
      t.journal.filter f = s.journal.filter f := by
    rw [eq,List.filter_append,List.filter_eq_nil_iff.mpr miss,List.append_nil]
  constructor
  all_goals
    apply none
    intro w hw
    rw [tag w hw]
    exact Bool.false_ne_true

theorem Notified.after (h : Notified d i s) (phase : EventPhase s t i) : Prepared d i t := by
  have tick := (phase.result h.noEvent).before h.events
  rcases phase with rfl | ⟨ev,rest,up,_,_,_,dev,tx,burst⟩
  · exact ⟨h.held,h.stopped,h.tx,h.noTx,h.other,tick,h.events.disabled,h.events.groups⟩
  · obtain ⟨other,noTx⟩ := exclude burst
    refine ⟨?_,?_,tx.trans h.tx,noTx.trans h.noTx,?_,tick,?_,?_⟩
    · rw [dev]
      exact h.held.trans ⟨rfl,rfl,fun _ e => ⟨e,rfl⟩⟩
    · rw [dev]
      exact h.stopped
    · rw [dev]
      exact h.other.frame rfl rfl other
    · rw [dev]
      exact h.events.disabled
    · rw [dev]
      exact h.events.groups

theorem Prepared.receive (h : Prepared d i s) (r : Receive s t) : Prepared d i t := by
  refine ⟨h.held.trans r.dev.held,?_,r.tx.trans h.tx,r.log.tx.trans h.noTx,h.control.rx r.dev r.log⟩
  have flag : t.nic.ctrl.txSqDestroyed = s.nic.ctrl.txSqDestroyed :=
    congrArg (fun a => a.ctrl.txSqDestroyed) r.dev.same
  have tail : t.nic.ctrl.txTail = s.nic.ctrl.txTail :=
    congrArg (fun a => a.ctrl.txTail) r.dev.same
  rw [flag,tail]
  exact h.stopped

theorem prepared (i : Ena.Input) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (rearm : Rearmed cfg d m) (read : d.ctrl.readRequest = none)
    (muted : Muted d) (wait : Waiting cfg d m) (hw : UserReady cfg d m) :
    Prepared d i (prepareService cfg d m i []) := by
  let s := beginStep cfg d m
  let ctl := serviceControl s i
  let rx := finishRx ctl i
  obtain ⟨_,admin,event⟩ := control_cut i dma read muted wait hw
  have p : Prepared d i rx := (admin.after event).receive (finish_receive ctl i)
  have final := Service.Shadow.deferred_stable s i
  have fixed : Service.Shadow.Fixed cfg rx.nic rx.ram :=
    Service.Shadow.Fixed.progress (s := s) rearm.fixed final.progress
  have current : regCurrent rx Reg.acqTail = true := by
    rw [Service.Shadow.tail_cur,
      (Service.Shadow.same_of_full (off := Reg.acqTail) final.bar (by decide)).reg]
    exact (Service.Shadow.tail_cur _).mp rearm.current
  have ver : repair rx Reg.ver = rx := ite_eq_left fixed.ver
  have ctrl : repair rx Reg.ctrlVer = rx := ite_eq_left fixed.ctrlVer
  have cap : repair rx Reg.caps = rx := ite_eq_left fixed.caps
  have sts : repair rx Reg.devSts = rx := ite_eq_left fixed.devSts
  have acq : repair rx Reg.acqTail = rx := ite_eq_left current
  change Prepared d i (repair (repair (repair (repair (repair rx Reg.ver)
    Reg.ctrlVer) Reg.caps) Reg.devSts) Reg.acqTail)
  rw [ver,ctrl,cap,sts,acq]
  exact p

end Kernel.Proofs.Direct.DmaRun
