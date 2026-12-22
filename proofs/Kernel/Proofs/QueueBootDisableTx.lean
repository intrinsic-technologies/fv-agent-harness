import Kernel.Proofs.QueueBootTxSeat
import Kernel.Proofs.NicBarDisableStep
import Kernel.Proofs.FlowCertEventControl
import Kernel.Proofs.RunServiceRunning

namespace Kernel.Proofs.Direct.NicBar.LinkDisable
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Guarantees
open Kernel.Spec.Platform Kernel.Spec.Execution
open FlowCert (disableBytes armAdmin)
open NicAdmin (wire AqBytes)
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

structure TxSame (z d : Ena.Device) : Prop where
  queue : z.tx = d.tx
  latch : z.ctrl.txCqBase = d.ctrl.txCqBase ∧ z.ctrl.txDepth = d.ctrl.txDepth
  intact : z.ctrl.txSqDestroyed = d.ctrl.txSqDestroyed ∧ z.ctrl.txCqDestroyed = d.ctrl.txCqDestroyed

variable {e : PlatformEnv} {sig : SignalSchedule} {b x y : PlatformState}
  {k : Nat} {o : StepObs} {m : Ram} {cfg : Ena.Config} {d z u : Ena.Device}

theorem TxSame.refl (d : Ena.Device) : TxSame d d := ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩

theorem TxSame.trans (a : TxSame d z) (b : TxSame z u) : TxSame d u :=
  ⟨a.queue.trans b.queue,⟨a.latch.1.trans b.latch.1,a.latch.2.trans b.latch.2⟩,
    a.intact.1.trans b.intact.1,a.intact.2.trans b.intact.2⟩

theorem TxSame.ofPersistent (eq : persistent z = persistent d) : TxSame z d := by
  have queue := congrArg Ena.Device.tx eq
  have base := congrArg (fun a : Ena.Device => a.ctrl.txCqBase) eq
  have depth := congrArg (fun a : Ena.Device => a.ctrl.txDepth) eq
  have sq := congrArg (fun a : Ena.Device => a.ctrl.txSqDestroyed) eq
  have cq := congrArg (fun a : Ena.Device => a.ctrl.txCqDestroyed) eq
  exact ⟨queue,⟨base,depth⟩,sq,cq⟩

theorem Request.serviceTxSame (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (req : Request s.nic)
    (tail : s.nic.ctrl.adminTail = some 11) (posted : s.nic.rx.map (·.posted) = some 32)
    (regs : AdminRegs cfg s.ram) (bytes : AqBytes s.ram 10 (wire 10 disableBytes)) :
    TxSame (adminPhase (readPhase s i) i).nic s.nic := by
  have rd : readPhase s i = s := by simp only [readPhase,req.read]
  rw [rd]
  simp only [adminPhase,tail]
  split
  · rw [FlowCert.disableNotify (withCtrl s {s.nic.ctrl with adminTail := none}) i dma regs
      req.head req.reset req.clean posted req.openAQ bytes]
    simp only [FlowCert.completedDevice]
    repeat' split
    all_goals exact ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩
  · exact .refl _

theorem Request.edgeTxSame (pre : Request x.nic.dev)
    (rx : RunService.Active e sig b 0 [] k x)
    (edge : Edge e sig k x y o) (ret : retiredMemory e (raiseSignal (sig k) x) = some m)
    (s : Kernel.Proofs.Checked.Ena.Step x.nic.cfg m)
    (handled : o.mmioWrites.foldl handle (beginStep x.nic.cfg x.nic.dev m) = s)
    (armed : s.nic = armAdmin x.nic.dev 11)
    (regs : AdminRegs x.nic.cfg s.ram) (bytes : AqBytes s.ram 10 (wire 10 disableBytes)) :
    TxSame y.nic.dev x.nic.dev := by
  have dma := rx.scheduled.dma
  let i := e.nicInput (raiseSignal (sig k) x).stepNum
  let a := adminPhase (readPhase s i) i
  let t := eventSuffix a i
  have req : Request s.nic := by
    rw [armed]
    exact ⟨pre.read,pre.tail,pre.pending,pre.tx,pre.head,pre.reset,pre.clean,pre.was,pre.openAQ⟩
  have posted : s.nic.rx.map (·.posted) = some 32 := by
    rw [armed]
    change x.nic.dev.rx.map (·.posted) = some 32
    obtain ⟨_,run⟩ := rx
    rw [run.ring.queue]
    rfl
  have pending : s.nic.ctrl.adminTail = some 11 := by rw [armed]; rfl
  have first : TxSame s.nic x.nic.dev := by
    rw [armed]
    exact ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩
  have tx := req.serviceTxSame s i dma pending posted regs bytes
  have input : RxPost.Programmed s.nic := by
    rw [armed]
    exact rx.rxReady.toProgrammed.keep rfl rfl
  have middle := req.serviceRx s i dma pending posted regs bytes input
  have suffix : persistent t.nic = persistent a.nic := by
    have same := congrArg persistent (FlowCert.eventSuffix_nic a i)
    exact same
  have target : RxPost.Programmed t.nic :=
    middle.keep (by unfold t; rw [FlowCert.eventSuffix_nic a i])
      (by unfold t; rw [FlowCert.eventSuffix_nic a i])
  have post := (req.service s i dma pending posted regs bytes).1.keep suffix
  have tail : ControlTail t y o := by
    have raised := (raised_fields (sig k) x).1
    have ctrl := control_tail edge ret (by rw [raised]; exact dma)
    rw [raised,handled,control_split] at ctrl
    exact ctrl post.quiet.1 post.quiet.2 (.inl target)
  have last : persistent y.nic.dev = persistent t.nic := by
    have same := congrArg persistent tail.dev.same
    exact same
  exact (TxSame.ofPersistent last).trans ((TxSame.ofPersistent suffix).trans (tx.trans first))

end Kernel.Proofs.Direct.NicBar.LinkDisable

namespace Kernel.Proofs.Direct.NicBar
open Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false

theorem TxSeat.transport {x y : PlatformState} (seat : TxSeat x)
    (same : LinkDisable.TxSame y.nic.dev x.nic.dev)
    (fr : Frame EgressRun.TxIndices x.cpu.external y.cpu.external) : TxSeat y :=
  ⟨same.queue.trans seat.queue,seat.words.frame fr,
    ⟨same.latch.1.trans seat.latch.1,same.latch.2.trans seat.latch.2⟩,
    same.intact.1.trans seat.intact.1,same.intact.2.trans seat.intact.2⟩

end Kernel.Proofs.Direct.NicBar
