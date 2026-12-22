import Kernel.Proofs.EgressRunProgress
import Kernel.Proofs.RunIngressCoverage

namespace Kernel.Proofs.Direct.EgressRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Spec.Execution
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {cfg : Ena.Config} {m : Ram} {d : Ena.Device} {e : PlatformEnv}
  {a : PlatformState} {t : BusCpu} {p n : Nat} {f : ByteArray}

private def bellState (d : Ena.Device) :=
  (d.ctrl.adminTail,d.ctrl.readRequest,d.ctrl.txCompleted)

private theorem bell_control (s : Kernel.Proofs.Checked.Ena.Step cfg m) (x : MmioWriteEvent)
    (tx : x.offset = Reg.txSqDb) : bellState (handle s x).nic = bellState s.nic := by
  have reset : (x.offset == Reg.devCtl) = false := by rw [tx]; decide
  have read : (x.offset == Reg.mmioRead) = false := by rw [tx]; decide
  have admin : (x.offset == Reg.aqDb) = false := by rw [tx]; decide
  have credit : (x.offset == Reg.aenqHead) = false := by rw [tx]; decide
  have rx : (x.offset == Reg.rxSqDb) = false := by rw [tx]; decide
  let u := setReg s x.offset sentinel.toNat
  have same : u.nic = s.nic := RunService.field_nic s _ _ _ _
  refine Eq.trans ?_ (congrArg bellState same)
  simp only [handle,reset,read,admin,credit,rx,Bool.false_eq_true,ite_false]
  repeat' first | rfl | split

private theorem tx_control (d : Ena.Device)
    (tx : ∀ ev ∈ barEvents cfg m, ev.offset = Reg.txSqDb) :
    bellState (captured cfg d m).nic = bellState d := by
  apply List.foldlRecOn (motive := fun t : Kernel.Proofs.Checked.Ena.Step cfg m => bellState t.nic = bellState d)
    _ _ rfl
  exact fun t eq x hx => (bell_control t x (tx x hx)).trans eq

theorem OnTx.service
    (h : OnTx (prepared a.nic.cfg a.nic.dev t.external.ram (e.nicInput a.stepNum)).nic p n)
    (bus : BusStep e a t) (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma)
    (writes : DmaRun.ServiceTargets a.nic.cfg a.nic.dev t.external.ram (e.nicInput a.stepNum))
    (tx : ∀ ev ∈ barEvents a.nic.cfg t.external.ram, ev.offset = Reg.txSqDb)
    (read : a.nic.dev.ctrl.readRequest = none) (empty : a.nic.dev.ctrl.adminTail = none)
    (wire : WireAt t.external.ram p f) (ring : CqRing a.nic.dev a.cpu.external)
    (cpu : Frame CqBytes a.cpu.external t.external.ram) :
    let out := (Direct.complete e a t).1
    RunIngress.ServiceAt e a ∧ CqRing out.nic.dev out.cpu.external ∧
      a.nic.dev.ctrl.txCompleted ≤ out.nic.dev.ctrl.txCompleted := by
  let i := e.nicInput a.stepNum
  let cap := captured a.nic.cfg a.nic.dev t.external.ram
  let s := prepared a.nic.cfg a.nic.dev t.external.ram i
  let io := applyBar0Writes a.nic.cfg a.nic.dev t.external.ram i
  have keep := tx_control a.nic.dev tx
  have tail : cap.nic.ctrl.adminTail = none := (congrArg Prod.fst keep).trans empty
  have rd : cap.nic.ctrl.readRequest = none :=
    (congrArg (fun b => b.2.1) keep).trans read
  have pre : txView s.nic = txView cap.nic :=
    prepared_idle (cfg := a.nic.cfg) (d := a.nic.dev) (m := t.external.ram) i rfl rd tail
  have count : s.nic.ctrl.txCompleted = a.nic.dev.ctrl.txCompleted :=
    (congrArg (fun z => z.ctrl.txCompleted) pre).trans (congrArg (fun b => b.2.2) keep)
  have reads := h.readsTx dma wire
  obtain ⟨clean,frame⟩ := DmaRun.prepare_inputs dma writes.prepare
  refine ⟨.of_bus bus writes (.of_targets writes ?_ ?_ ?_) (.empty tail),
    ring.retire (e := e) (t := t) dma cpu writes count (h.request dma wire) reads.sources,?_⟩
  · intro ev hit rx
    exact absurd ((tx ev hit).symm.trans rx) (by decide)
  · intro _ pending _
    change cap.nic.ctrl.adminTail.isSome = true at pending
    rw [tail] at pending
    contradiction
  · intro _ _
    exact h.readsTx dma (wire.during s frame)
  · have source := (DmaRun.paired_fetch (s := s) (t := s) ⟨rfl,rfl,rfl⟩ i reads
      (.refl _) (DmaRun.keeps_self reads.sources) clean).2
    have le : a.nic.dev.ctrl.txCompleted ≤ io.nic.ctrl.txCompleted := by
      rw [← count,← source.count]
      change _ ≤ (completeTx (DmaRun.fetch s i) i.txReady).nic.ctrl.txCompleted
      rcases DmaRun.completion_state (DmaRun.fetch s i) i.txReady with eq | ⟨_,_,_,eq⟩
      · rw [eq]; exact Nat.le_refl _
      · rw [eq]; exact Nat.le_succ _
    have rx := DmaRun.async_frame a.nic.cfg io.nic io.ram (e.rxFrames a.stepNum) i
    have same := congrArg (fun z => z.ctrl.txCompleted) rx.same
    exact Nat.le_trans le (Nat.le_of_eq same.symm)

end Kernel.Proofs.Direct.EgressRun
