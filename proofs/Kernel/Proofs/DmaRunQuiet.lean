import Kernel.Proofs.DmaRunAdvance
import Kernel.Proofs.DmaRunPending

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open RunSecurity
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {d z : Ena.Device} {i : Ena.Input}
  {ws : List DmaWrite} {fs : List ByteArray} {s t : Kernel.Proofs.Checked.Ena.Step cfg m}
  {k : Nat} {o : TraceEvents}

theorem Completion.le (h : Completion s t) : s.nic.ctrl.txCompleted ≤ t.nic.ctrl.txCompleted := by
  rcases h with rfl | ⟨_,_,_,eq,_⟩
  · exact Nat.le_refl _
  · rw [eq]
    exact Nat.le_succ _

theorem Discharged.older (h : Discharged cfg d m z fs ws) :
    ∀ x ∈ ws, ∀ id p flag, x.cause = .txCq id p flag → p < z.ctrl.txCompleted := by
  intro x hx id p flag cause
  have entry : x ∈ Dma.txCompletionWrites ws :=
    List.mem_filter.mpr ⟨hx,by rw [cause]⟩
  rcases h with none | ⟨_,_,count,_,_,tag,_⟩
  · rw [none] at entry
    contradiction
  · have pos := (Kernel.Spec.Ena.DmaCause.txCq.inj (cause.symm.trans (tag x entry))).2.1
    rw [pos,count]
    exact Nat.lt_succ_self _

structure Quiet (cfg : Ena.Config) (d : Ena.Device) (m : Ram) (i : Ena.Input)
    (z : Ena.Device) (ws : List DmaWrite) : Prop where
  prog : Progress d z
  control : Control cfg d m i z ws
  count : d.ctrl.txCompleted ≤ z.ctrl.txCompleted
  older : ∀ x ∈ ws, ∀ id p flag, x.cause = .txCq id p flag → p < z.ctrl.txCompleted

theorem Quiet.prior (h : Quiet cfg d m i z (o k).deviceJournal)
    (past : PriorTx o k d.ctrl.txCompleted) : PriorTx o (k+1) z.ctrl.txCompleted := by
  intro j hj
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | rfl
  · exact fun x hx id p flag tag => Nat.lt_of_lt_of_le (past j lt x hx id p flag tag) h.count
  · exact h.older

theorem quiet (e : PlatformEnv) {a : PlatformState}
    (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma)
    (rearm : Service.Shadow.Rearmed a.nic.cfg a.nic.dev a.cpu.external)
    (read : a.nic.dev.ctrl.readRequest = none) (groups : a.nic.dev.ctrl.groups = 0)
    (wait : Waiting a.nic.cfg a.nic.dev a.cpu.external)
    (hw : UserReady a.nic.cfg a.nic.dev a.cpu.external)
    (reads : EgressRun.ReadsTx a.nic.cfg a.nic.dev a.cpu.external) :
    Quiet a.nic.cfg a.nic.dev a.cpu.external (e.nicInput a.stepNum)
      (service e a a.cpu.external).nic.dev (Kernel.Proofs.Checked.Platform.scheduledWrites e a) := by
  let i := e.nicInput a.stepNum
  let f := e.rxFrames a.stepNum
  obtain ⟨control,paid⟩ := service_result e (a := a) dma rearm read (.inl groups) wait hw reads
  refine ⟨progress i f dma rearm.events read wait,control,?_,paid.older⟩
  let s := prepareService a.nic.cfg a.nic.dev a.cpu.external i []
  let io := applyBar0Writes a.nic.cfg a.nic.dev a.cpu.external i
  have p : Prepared a.nic.dev i s := prepared i dma rearm read (.inl groups) wait hw
  have targets := user_targets i dma rearm.events read (.inl groups) wait hw
  have clean := (prepare_inputs dma targets.prepare).1
  have geometry := targets.tx
  rw [rearm.events] at clean geometry
  have pair : Same s s := ⟨rfl,rfl,rfl⟩
  obtain ⟨_,ready,c⟩ := paired_tx pair i dma reads p.held (keeps_self reads.sources) clean geometry
  have le : a.nic.dev.ctrl.txCompleted ≤ io.nic.ctrl.txCompleted := by
    unfold io applyBar0Writes
    rw [rearm.events,← ready.count]
    exact c.le
  have rx := async_frame a.nic.cfg io.nic io.ram f i
  have same := congrArg (fun x => x.ctrl.txCompleted) rx.same
  exact Nat.le_trans le (Nat.le_of_eq same.symm)

theorem InputByte.nic {w : InitialWorld} {p : Addr} (h : InputByte p) : NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
  left
  change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000
  unfold InputByte at h
  omega

end Kernel.Proofs.Direct.DmaRun
