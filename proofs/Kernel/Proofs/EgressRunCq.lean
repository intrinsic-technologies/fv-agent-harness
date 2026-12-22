import Kernel.Proofs.EgressRunFetch
import Kernel.Proofs.DmaRunDataWrites
import Kernel.Proofs.DmaRunFinish
import Kernel.Proofs.RunServiceAsync

namespace Kernel.Proofs.Direct.EgressRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {u v : Kernel.Proofs.Checked.Ena.Step cfg m} {d z : Ena.Device}
  {s : TraceStates} {o : TraceEvents} {k : Nat} {ws : List DmaWrite}

def CqStep (d z : Ena.Device) (ws : List DmaWrite) : Prop :=
  d.ctrl.txCompleted ≤ z.ctrl.txCompleted ∧
    ∀ x ∈ ws, ∀ i p f, x.cause = .txCq i p f → p < z.ctrl.txCompleted

structure CqHistory (s : TraceStates) (o : TraceEvents) (k : Nat) : Prop where
  older : ∀ t < k, ∀ x ∈ (o t).deviceJournal, ∀ i p f, x.cause = .txCq i p f →
    p < (s k).nic.dev.ctrl.txCompleted

theorem CqHistory.init : CqHistory s o 0 :=
  ⟨fun _ lt => (Nat.not_lt_zero _ lt).elim⟩

theorem CqHistory.fresh (h : CqHistory s o k) :
    ∀ t < k, ∀ x ∈ (o t).deviceJournal, ∀ i f,
      x.cause ≠ .txCq i (s k).nic.dev.ctrl.txCompleted f :=
  fun t lt x mem i f eq => Nat.lt_irrefl _ (h.older t lt x mem i _ f eq)

theorem CqHistory.next (h : CqHistory s o k)
    (step : CqStep (s k).nic.dev (s (k+1)).nic.dev (o k).deviceJournal) :
    CqHistory s o (k+1) := by
  constructor
  intro t ht x mem i p f cause
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with lt | rfl
  · exact Nat.lt_of_lt_of_le (h.older t lt x mem i p f cause) step.1
  · exact step.2 x mem i p f cause

private def stamp (a : Kernel.Proofs.Checked.Ena.Step cfg m) := (a.nic.ctrl.txCompleted,a.journal)

private theorem one_stamp (hit : txOne u = some v) : stamp v = stamp u := by
  unfold txOne at hit
  obtain ⟨q,_,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨⟨id,f⟩,_,out⟩ := Option.bind_eq_some_iff.mp rest
  cases out
  rfl

private theorem consume_stamp (a : Kernel.Proofs.Checked.Ena.Step cfg m) (n : Nat) :
    stamp (consume txOne a n) = stamp a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [consume]
    cases eq : txOne a with
    | none => rfl
    | some b => exact (ih b).trans (one_stamp eq)

private theorem notify_stamp (a : Kernel.Proofs.Checked.Ena.Step cfg m) (tail : Nat) :
    stamp (ioNotify a true tail) = stamp a := by
  simp only [ioNotify,queue,Id.run,pure,ite_true]
  split <;> first | rfl | skip
  split <;> first | rfl | skip
  split <;> first | rfl | exact consume_stamp _ _

private theorem fetch_stamp (a : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) :
    stamp (DmaRun.fetch a i) = stamp a := by
  unfold DmaRun.fetch
  split
  · rfl
  · split
    · exact notify_stamp _ _
    · rfl

private theorem mem_tx {x : DmaWrite} {id p : Nat} {f : Bool}
    (mem : x ∈ ws) (cause : x.cause = .txCq id p f) : x ∈ Dma.txCompletionWrites ws :=
  List.mem_filter.mpr ⟨mem,by rw [cause]⟩

private def Older (p : Nat) (a : Kernel.Proofs.Checked.Ena.Step cfg m) : Prop :=
  ∀ x ∈ a.journalRev, ∀ j n f, x.cause = .txCq j n f → n < p

private theorem Older.byte {p id : Nat} {f : Bool} (h : Older (p+1) u)
    (addr : Nat) (v : UInt8) :
    Older (p+1) (putByte u addr v (.txCq id p f)) := by
  dsimp only [putByte]
  split
  · intro x mem j n g eq
    rcases List.mem_cons.mp mem with rfl | old
    · cases eq
      exact Nat.lt_succ_self _
    · exact h x old j n g eq
  · exact h

private theorem Older.field {p id : Nat} {f : Bool} (h : Older (p+1) u)
    (addr len v : Nat) :
    Older (p+1) (putField u addr len v (.txCq id p f)) := by
  unfold putField
  apply List.foldlRecOn (motive := Older (p+1)) _ _ h
  intro t ok j _
  exact ok.byte _ _

private theorem Older.ctrl {p : Nat} (h : Older p u) (c : ControllerState) :
    Older p (withCtrl u c) := h

private theorem Older.journal {p : Nat} (h : Older p u) :
    ∀ x ∈ u.journal, ∀ j n f, x.cause = .txCq j n f → n < p :=
  fun x mem => h x (List.mem_reverse.mp mem)

private theorem cq_complete (b : Kernel.Proofs.Checked.Ena.Step cfg m) (ready : Bool)
    (prior : d.ctrl.txCompleted ≤ b.nic.ctrl.txCompleted)
    (empty : Dma.txCompletionWrites b.journal = []) :
    CqStep d (completeTx b ready).nic (completeTx b ready).journal := by
  have start (k : Nat) : Older k b := by
    intro x mem j n f eq
    have hit := mem_tx (ws := b.journal) (List.mem_reverse.mpr mem) eq
    rw [empty] at hit
    contradiction
  have unchanged : CqStep d b.nic b.journal :=
    ⟨prior,fun x mem => start _ x (List.mem_reverse.mp mem)⟩
  dsimp only [completeTx]
  split
  · exact unchanged
  · split
    · refine ⟨Nat.le_succ_of_le prior,Older.journal ?_⟩
      apply Older.ctrl
      apply Older.byte
      iterate 3 apply Older.field
      exact start _
    · exact unchanged

variable [Kernel.Proofs.NetworkConfig]

omit [Kernel.Proofs.NetworkConfig] in
theorem cq_service (a : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (prior : d.ctrl.txCompleted ≤ a.nic.ctrl.txCompleted)
    (empty : Dma.txCompletionWrites a.journal = []) :
    CqStep d (serviceTx a i).nic (serviceTx a i).journal := by
  let b := DmaRun.fetch a i
  have same : b.nic.ctrl.txCompleted = a.nic.ctrl.txCompleted :=
    congrArg Prod.fst (fetch_stamp a i)
  have log : b.journal = a.journal := congrArg Prod.snd (fetch_stamp a i)
  have _ := dma
  exact cq_complete b i.txReady (by rw [same]; exact prior) (by rw [log,empty])

omit [Kernel.Proofs.NetworkConfig] in
theorem cq_retire (e : PlatformEnv) (a : PlatformState) (t : BusCpu)
    (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma)
    (prior : a.nic.dev.ctrl.txCompleted ≤
      (prepared a.nic.cfg a.nic.dev t.external.ram (e.nicInput a.stepNum)).nic.ctrl.txCompleted)
    (empty : Dma.txCompletionWrites
      (prepared a.nic.cfg a.nic.dev t.external.ram (e.nicInput a.stepNum)).journal = []) :
    CqStep a.nic.dev (complete e a t).1.nic.dev (complete e a t).2.deviceJournal := by
  let i := e.nicInput a.stepNum
  let io := applyBar0Writes a.nic.cfg a.nic.dev t.external.ram i
  have tx : CqStep a.nic.dev io.nic io.journal := cq_service _ i dma prior empty
  have frame := RunService.async a.nic.cfg io.nic io.ram (e.rxFrames a.stepNum) i
  have log := DmaRun.async_logs a.nic.cfg io.nic io.ram (e.rxFrames a.stepNum) i io.journal
  have count : (complete e a t).1.nic.dev.ctrl.txCompleted = io.nic.ctrl.txCompleted :=
    congrArg (fun dev => dev.ctrl.txCompleted) frame.other
  have writes : Dma.txCompletionWrites (complete e a t).2.deviceJournal =
      Dma.txCompletionWrites io.journal := log.tx
  refine ⟨by rw [count]; exact tx.1,?_⟩
  intro x mem j p f cause
  have hit := mem_tx mem cause
  rw [writes] at hit
  rw [count]
  exact tx.2 x (List.mem_filter.mp hit).1 j p f cause

theorem CqHistory.after {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {t : BusCpu} (h : CqHistory (traceWith e sig b) (obsWith e sig b) k)
    (hb : Booted pin w e b) (cpu : BusStep e (steppedWith e sig b k) t)
    (prior : let a := steppedWith e sig b k
      a.nic.dev.ctrl.txCompleted ≤
        (prepared a.nic.cfg a.nic.dev t.external.ram (e.nicInput a.stepNum)).nic.ctrl.txCompleted)
    (empty : let a := steppedWith e sig b k
      Dma.txCompletionWrites (prepared a.nic.cfg a.nic.dev t.external.ram
        (e.nicInput a.stepNum)).journal = []) :
    CqHistory (traceWith e sig b) (obsWith e sig b) (k+1) := by
  apply h.next
  obtain ⟨state,obs,_⟩ := next_trace cpu.retire
  rw [state,obs,← (raised_fields (sig k) (traceWith e sig b k)).1]
  apply cq_retire e _ t _ prior empty
  have eq : (steppedWith e sig b k).nic.cfg = b.nic.cfg :=
    (congrArg NicState.cfg (raised_fields (sig k) (traceWith e sig b k)).1).trans
      (RunIngress.trace_cfg e sig b k)
  rw [eq]
  exact (entry hb).dma

end Kernel.Proofs.Direct.EgressRun
