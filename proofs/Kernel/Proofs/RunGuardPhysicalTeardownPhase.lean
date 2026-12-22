import Kernel.Proofs.DmaRunSqStatus
import Kernel.Proofs.EgressRunProgress

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardPhysicalTeardown
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open EgressRun RunService
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k j h r p : Nat} {o : StepObs}
  {f : ByteArray} {live : List RxCompletion}

variable {d z : Ena.Device} {n : Nat} {cfg : Ena.Config} {m : Ram}
  {s : Kernel.Proofs.Checked.Ena.Step cfg m} {A B : Prop}

def Phase (destroy : Prop) (d : Ena.Device) (p n : Nat) : Prop :=
  (ReadyToFetch d p ∧ n = p ∧ (destroy → DmaRun.SqPending d)) ∨
    (d.ctrl.txTail = none ∧ (d.ctrl.txPending = [] ∨
      d.ctrl.txPending = [0] ∧ d.ctrl.txCompleted = p ∧ n = p + 1))

omit [Kernel.Proofs.NetworkConfig] in
theorem Phase.start (old : OnTx d p n) : Phase False d p n := by
  cases old with
  | queued ready => exact .inl ⟨ready,rfl,False.elim⟩
  | pending ack => exact .inr ⟨ack.tail,.inr ⟨ack.pending,ack.completed,rfl⟩⟩
  | done slot => exact .inr ⟨slot.tail,.inl slot.pending⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Phase.readsTx (old : Phase A d p n) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (wire : WireAt m p f) : ReadsTx cfg d m := by
  rcases old with ⟨ready,_,_⟩ | ⟨tail,empty | ⟨single,_,_⟩⟩
  · exact ready.readsTx dma wire
  · exact .idle tail empty
  · exact .pending tail single (by decide)

theorem Phase.debt {tr : TraceStates} {obs : TraceEvents}
    (old : Phase True (tr k).nic.dev p (Tx.emittedCount obs k))
    (timeout : Timeout w tr obs k j p 0 f)
    (dma : (tr k).nic.cfg.dma = c6iMetalLayout.nicDma) (wire : WireAt (tr k).cpu.external p f) :
    UserDebt w tr obs k (tr k) := by
  rcases old with ⟨ready,rank,reason⟩ | ⟨tail,empty | ⟨wait,count,rank⟩⟩
  · exact timeout.waiting (ready.waiting dma wire) dma (reason trivial) rank
  · exact .idle tail empty
  · exact timeout.draining tail wait count rank

omit [Kernel.Proofs.NetworkConfig] in
theorem Phase.prepare (old : Phase A d p n) (held : DmaRun.TxHeld d z)
    (keep : ReadyToFetch d p → (A → DmaRun.SqPending d) →
      z.ctrl.txTail = none ∨ (z.ctrl.txSqDestroyed = false ∧ (B → DmaRun.SqPending z))) :
    Phase B z p n := by
  rcases old with ⟨ready,rank,why⟩ | ⟨none,done⟩
  · cases live : z.ctrl.txTail with
    | none => exact .inr ⟨live,.inl (held.pending.trans ready.pending)⟩
    | some v =>
      obtain ⟨before,tx⟩ := held.tail _ live
      obtain ⟨enabled,reason⟩ := (keep ready why).resolve_left (by simp [live])
      obtain ⟨q,eq,props⟩ := ready.queue
      exact .inl ⟨⟨⟨q,tx.trans eq,props⟩,enabled,live.trans (before.symm.trans ready.tail),
        held.pending.trans ready.pending,held.count.trans ready.completed⟩,rank,reason⟩
  · refine .inr ⟨?_,?_⟩
    · cases tail : z.ctrl.txTail with
      | none => rfl
      | some v =>
        have bad := (held.tail v tail).1
        rw [none] at bad
        contradiction
    · rw [held.pending,held.count]
      exact done

omit [Kernel.Proofs.NetworkConfig] in
theorem Phase.view (old : Phase A d p n) (same : txView z = txView d) :
    Phase A z p n := by
  apply old.prepare (held_view same)
  intro ready why
  refine .inr ⟨(congrArg (fun v => v.ctrl.txSqDestroyed) same).trans ready.enabled,?_⟩
  have before : A → DmaRun.SqPending (txView d) := why
  rw [← same] at before
  exact before

omit [Kernel.Proofs.NetworkConfig] in
theorem Phase.ack (tail : d.ctrl.txTail = none) (single : d.ctrl.txPending = [0])
    (count : d.ctrl.txCompleted = p) (step : Acknowledging d z) : Phase A z p (p+1) := by
  rcases step with rfl | rfl
  · exact .inr ⟨tail,.inr ⟨single,count,rfl⟩⟩
  · exact .inr ⟨tail,.inl rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Phase.transmit (old : Phase A s.nic p n) (i : Ena.Input)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (wire : WireAt s.ram p f) (initial : s.txFrames = []) :
    Phase A (serviceTx s i).nic p (n + (serviceTx s i).txFrames.reverse.length) := by
  rcases old with ⟨ready,rfl,why⟩ | ⟨tail,empty | ⟨single,count,rfl⟩⟩
  · cases go : i.txFetchReady with
    | false =>
      rw [ready.defer go,initial]
      exact .inl ⟨ready,rfl,why⟩
    | true =>
      obtain ⟨sent,q,_,_,ack⟩ := ready.send dma wire go
      rw [sent,initial]
      exact Phase.ack (d := advanceHead s.nic q) rfl rfl ready.completed ack
  · rw [idle_service i tail empty,initial]
    exact .inr ⟨tail,.inl empty⟩
  · obtain ⟨nil,ack⟩ := pending_service i dma tail single
    rw [nil,initial]
    exact Phase.ack tail single count ack

omit [Kernel.Proofs.NetworkConfig] in
theorem Phase.retire {a : PlatformState} {t : BusCpu}
    (old : Phase A (prepared a.nic.cfg a.nic.dev t.external.ram (e.nicInput a.stepNum)).nic p n)
    (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma) (wire : WireAt t.external.ram p f)
    (targets : DmaRun.ServiceTargets a.nic.cfg a.nic.dev t.external.ram (e.nicInput a.stepNum)) :
    Phase A (Direct.complete e a t).1.nic.dev p (n + (Direct.complete e a t).2.txFrames.length) := by
  let i := e.nicInput a.stepNum
  let stage := prepared a.nic.cfg a.nic.dev t.external.ram i
  let io := applyBar0Writes a.nic.cfg a.nic.dev t.external.ram i
  have tx : Phase A io.nic p (n + io.txFrames.length) :=
    old.transmit i dma (wire.during stage (DmaRun.prepare_inputs dma targets.prepare).2)
      (prepare_frames ..)
  exact tx.view (rx_view (DmaRun.async_frame a.nic.cfg io.nic io.ram (e.rxFrames a.stepNum) i))

end Kernel.Proofs.Direct.RunGuardPhysicalTeardown
