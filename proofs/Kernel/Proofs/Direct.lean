import Kernel.Proofs.CheckedExecution
import Kernel.Spec.Guarantees.Common

namespace Kernel.Proofs.Direct

open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Statement
open Kernel.Spec.Platform Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 900000

abbrev BusCpu := X86.State Uart.Bus
abbrev BusStep (e : PlatformEnv) (b : PlatformState) (t : BusCpu) :=
  letI : Bindings := mkStepBindings e.staticBindings b.tsc
  Uart.instruction b.cpu (e.uartStatus b.stepNum) = some (.next t)

def complete (e : PlatformEnv) (b : PlatformState) (t : BusCpu) : PlatformState × StepObs :=
  let input := e.nicInput b.stepNum
  let io := b.nic.checkedAfterInstruction t.external.ram input
  let (nic, ram, cursor, rx) := io.nic.checkedDeliverAsyncRx io.ram (e.rxFrames b.stepNum) b.rxCursor input
  let prev := b.cpu.traceEventsRev.length
  ({ cpu := {t with external := ram}, nic, stepNum := b.stepNum + 1,
     tsc := tscAfter e b 1, rxCursor := cursor },
   { portReads := extractNewPortReads prev t.traceEventsRev,
     portWrites := extractNewPortWrites prev t.traceEventsRev,
     mmioWrites := io.mmioWrites, txFrames := io.txFrames, rxFrames := rx,
     uartWrites := t.external.writesRev.reverse,
     deviceJournal := Kernel.Proofs.Checked.Platform.deviceJournal e b t.external.ram })

variable {e : PlatformEnv} {b b₀ b₁ c d : PlatformState} {sig : SignalSchedule}
variable {i j k n : Nat} {t : BusCpu} {o : StepObs}

theorem BusStep.retire (h : BusStep e b t) :
    Kernel.Proofs.Checked.Platform.step e b = .next (complete e b t).1 (complete e b t).2 := by
  letI : Bindings := mkStepBindings e.staticBindings b.tsc
  unfold Kernel.Proofs.Checked.Platform.step cpuStep Uart.runCpu
  rw [show Uart.instruction b.cpu (e.uartStatus b.stepNum) = some (.next t) from h]
  rfl

theorem BusStep.ram (h : BusStep e b t) :
    retiredMemory e b = some t.external.ram := by
  letI : Bindings := mkStepBindings e.staticBindings b.tsc
  unfold retiredMemory cpuStep Uart.runCpu
  rw [show Uart.instruction b.cpu (e.uartStatus b.stepNum) = some (.next t) from h]

theorem BusStep.stores (h : BusStep e b t) :
    storesAt e b = t.external.storesRev.reverse := by
  letI : Bindings := mkStepBindings e.staticBindings b.tsc
  unfold storesAt Uart.stores
  rw [show Uart.instruction b.cpu (e.uartStatus b.stepNum) = some (.next t) from h]

theorem BusStep.safe (h : BusStep e b t)
    (cs : BitVec.extractLsb' 0 2 b.cpu.CS.selector = 0#2) (ring : t.CPL = 0 ∨ t.CPL = 3) :
    Ring0StepSafe e b := by
  letI : Bindings := mkStepBindings e.staticBindings b.tsc
  refine ⟨cs, {t with external := t.external.ram}, ?_, ring⟩
  unfold cpuStep Uart.runCpu
  rw [show Uart.instruction b.cpu (e.uartStatus b.stepNum) = some (.next t) from h]

theorem retired_iff :
    Kernel.Proofs.Checked.Platform.step e b = .next c o ↔
    ∃ t, BusStep e b t ∧ c = (complete e b t).1 ∧ o = (complete e b t).2 := by
  constructor
  · intro h
    obtain ⟨u,hu⟩ := (next_iff_raw e b).mp ⟨c,o,h⟩
    obtain ⟨rfl,rfl⟩ := PlatformStepResult.next.inj (h.symm.trans (BusStep.retire hu))
    exact ⟨u,hu,rfl,rfl⟩
  · rintro ⟨u,hu,rfl,rfl⟩
    exact hu.retire

theorem next_trace (h : Kernel.Proofs.Checked.Platform.step e (steppedWith e sig b₀ k) = .next c o) :
    traceWith e sig b₀ (k+1) = c ∧ obsWith e sig b₀ k = o ∧
    obsPrefixWith e sig b₀ (k+1) = obsPrefixWith e sig b₀ k ++ [o] := by
  have eq : runWith e sig b₀ (k+1) = (c, obsPrefixWith e sig b₀ k ++ [o]) := by
    rw [runWith_succ]
    change Kernel.Proofs.Checked.Platform.step e (raiseSignal (sig k) (runWith e sig b₀ k).1) = _ at h
    change _ = (c,(runWith e sig b₀ k).2 ++ [o])
    generalize runWith e sig b₀ k = r at h ⊢
    cases r
    simp only at h ⊢
    rw [h]
  refine ⟨congrArg Prod.fst eq, ?_, congrArg Prod.snd eq⟩
  change transition ⟨e,sig⟩ k (stateAt ⟨e,sig⟩ b₀ k) = _ at h
  unfold obsWith obsAtRun
  rw [h]

theorem next_actual (h : RetiresAt e (steppedWith e sig b₀ k)) :
    Kernel.Proofs.Checked.Platform.step e (steppedWith e sig b₀ k) =
      .next (traceWith e sig b₀ (k+1)) (obsWith e sig b₀ k) := by
  obtain ⟨x,y,h⟩ := h
  obtain ⟨hs,ho,_⟩ := next_trace h
  rw [hs,ho,h]

def Edge (e : PlatformEnv) (sig : SignalSchedule) (k : Nat)
    (b c : PlatformState) (o : StepObs) : Prop :=
  Kernel.Proofs.Checked.Platform.step e (raiseSignal (sig k) b) = .next c o

theorem Edge.actual (h : Edge e sig k b c o) (atK : traceWith e sig b₀ k = b)
    (cover : CoveredPrefix e sig b₀ k) :
    CoveredPrefix e sig b₀ (k+1) ∧ traceWith e sig b₀ (k+1) = c ∧ obsWith e sig b₀ k = o := by
  subst b
  obtain ⟨hc,ho,_⟩ := next_trace (b₀ := b₀) (sig := sig) (k := k) h
  exact ⟨covered_succ_iff.mpr ⟨cover, fun hg => hg.not_retires ⟨_,_,h⟩⟩,hc,ho⟩

theorem Edge.timing (h : Edge e sig k b c o) :
    c.stepNum = b.stepNum + 1 ∧ c.tsc = tscAfter e b 1 ∧ c.nic.cfg = b.nic.cfg ∧
    c.rxCursor = b.rxCursor + o.rxFrames.length := by
  obtain ⟨u,_,rfl,rfl⟩ := retired_iff.mp h
  cases sig k <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem Edge.clock (h : Edge e sig k b c o) (hk : b.stepNum = k)
    (ht : b.tsc = e.clock.sample k) :
    c.stepNum = k+1 ∧ c.tsc = e.clock.sample (k+1) := by
  obtain ⟨hs,hc,_⟩ := h.timing
  rw [hs,hc,tscAfter,hk,ht,BitVec.add_comm,BitVec.sub_add_cancel]
  exact ⟨rfl,rfl⟩

abbrev Check := Nat → PlatformState → PlatformState → StepObs → Prop

inductive Span (e : PlatformEnv) (sig : SignalSchedule) (P : Check) :
    Nat → PlatformState → Nat → PlatformState → Prop
  | zero (i x) : Span e sig P i x i x
  | snoc {i x j y z o} :
      Span e sig P i x j y → Edge e sig j y z o → P j y z o → Span e sig P i x (j+1) z

variable {P Q : Check}

theorem Span.trans (h : Span e sig P i b j c) (h' : Span e sig P j c k d) :
    Span e sig P i b k d := by
  induction h' with
  | zero => exact h
  | snoc _ edge chk ih => exact .snoc ih edge chk

theorem Span.map (h : Span e sig P i b j c) (f : ∀ k x y z, Edge e sig k x y z →
    P k x y z → Q k x y z) : Span e sig Q i b j c := by
  induction h with
  | zero => exact .zero _ _
  | snoc _ edge chk ih => exact .snoc ih edge (f _ _ _ _ edge chk)

theorem Span.fold (h : Span e sig P i b j c) (R : Nat → PlatformState → Prop)
    (init : R i b)
    (step : ∀ k x y z, R k x → Edge e sig k x y z → P k x y z → R (k+1) y) :
    R j c := by
  induction h with
  | zero => exact init
  | snoc _ edge chk ih => exact step _ _ _ _ ih edge chk

theorem Span.traced (h : Span e sig P i b j c)
    (atI : traceWith e sig b₀ i = b) (cov : CoveredPrefix e sig b₀ i) :
    CoveredPrefix e sig b₀ j ∧ traceWith e sig b₀ j = c ∧
    ∀ k, i ≤ k → k < j →
      P k (traceWith e sig b₀ k) (traceWith e sig b₀ (k+1)) (obsWith e sig b₀ k) := by
  induction h with
  | zero => exact ⟨cov,atI,fun _ h1 h2 => False.elim (Nat.not_le.mpr h2 h1)⟩
  | @snoc k x y o _ edge chk ih =>
    obtain ⟨hc,atK,checks⟩ := ih
    obtain ⟨hc',atS,obs⟩ := edge.actual atK hc
    refine ⟨hc',atS,?_⟩
    intro l h₁ h₂
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h₂) with hl | rfl
    · exact checks l h₁ hl
    · rw [atK,atS,obs]
      exact chk

end Kernel.Proofs.Direct
