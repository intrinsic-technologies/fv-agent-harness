import Harness.Spec.KernelCompat
import Kernel.Spec.Guarantees.NetworkTransportIsolation

set_option autoImplicit false
namespace JobChannel.Integration.Budget

open Harness.Spec.KernelCompat
open Kernel.Spec Kernel.Spec.Statement Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport

private abbrev frames := Tx.txFramesCounterVal KernelLinkMap.pinned
private abbrev bytes := Tx.txBytesCounterVal KernelLinkMap.pinned

def published (s : TraceStates) (o : TraceEvents) (n : Nat) : List ByteArray :=
  (List.range n).flatMap fun k => (Tx.txDoorbellWrites (o k)).map fun e => submitted (s k) e.value.toNat

private theorem succ (s : TraceStates) (o : TraceEvents) (k : Nat) :
    published s o (k+1) = published s o k ++
      (Tx.txDoorbellWrites (o k)).map fun e => submitted (s k) e.value.toNat := by
  simp [published, List.range_succ]

private theorem gap (s : TraceStates) (o : TraceEvents) {j k : Nat} (jk : j ≤ k)
    (quiet : ∀ t, j ≤ t → t < k → Tx.txDoorbellWrites (o t) = []) :
    published s o k = published s o j := by
  induction jk with
  | refl => rfl
  | @step k h ih =>
    rw [succ, quiet k h (Nat.lt_succ_self _)]
    simpa using ih (fun t ht lt => quiet t ht (Nat.lt_succ_of_lt lt))

private theorem mono (f : Nat → Nat) {n : Nat} (step : ∀ k < n, f k ≤ f (k+1))
    {j k : Nat} (jk : j ≤ k) (kn : k ≤ n) : f j ≤ f k := by
  induction jk with
  | refl => exact Nat.le_refl _
  | @step k _ ih => exact Nat.le_trans (ih (Nat.le_of_succ_le kn)) (step k kn)

theorem covered {a : KernelArtifact} {w : InitialWorld} {s : TraceStates} {o : TraceEvents}
    (n : Nat) (mf : ∀ k < n, frames (s k) ≤ frames (s (k+1)))
    (mb : ∀ k < n, bytes (s k) ≤ bytes (s (k+1)))
    (pub : ∀ k < n, ∀ e ∈ Tx.txDoorbellWrites (o k), Transport.publication KernelLinkMap.pinned a w s o k e) :
    (published s o n).length ≤ frames (s n) ∧
      ((published s o n).map ByteArray.size).sum ≤ bytes (s n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [published]
    | succ k =>
      have prior (m : Nat) (lt : m < k+1) := ih m lt
        (fun i hi => mf i (Nat.lt_trans hi lt))
        (fun i hi => mb i (Nat.lt_trans hi lt))
        (fun i hi => pub i (Nat.lt_trans hi lt))
      rw [succ]
      cases hk : Tx.txDoorbellWrites (o k) with
      | nil =>
        have prev := prior k (Nat.lt_succ_self _)
        simpa using And.intro (Nat.le_trans prev.1 (mf k (Nat.lt_succ_self _)))
          (Nat.le_trans prev.2 (mb k (Nat.lt_succ_self _)))
      | cons e es =>
        have mem : e ∈ Tx.txDoorbellWrites (o k) := by rw [hk]; exact List.mem_cons_self
        obtain ⟨one, _, _, _, _, _, _, j, req, _, quiet, charge, _⟩ := pub k (Nat.lt_succ_self _) e mem
        have empty : es = [] := (List.cons.inj (hk.symm.trans one)).2
        obtain ⟨x, y, jx, xy, yk, _, _, _, _, frame, byte, _⟩ := charge
        have jk := req.1
        obtain ⟨pf, pb⟩ := prior j (Nat.lt_succ_of_lt jk)
        rw [empty, gap s o (Nat.le_of_lt jk) quiet]
        simp only [List.map_cons, List.map_nil, List.length_append, List.length_cons,
          List.length_nil, List.map_append, List.sum_append, List.sum_cons, List.sum_nil,
          Nat.add_zero]
        have fj := mono (fun t => frames (s t)) mf (Nat.le_of_lt jx) (by omega)
        have byj := mono (fun t => bytes (s t)) mb (Nat.le_of_lt (Nat.lt_trans jx xy)) (by omega)
        have fk := mono (fun t => frames (s t)) mf (show x+1 ≤ k+1 by omega) (Nat.le_refl _)
        have bk := mono (fun t => bytes (s t)) mb (show y+1 ≤ k+1 by omega) (Nat.le_refl _)
        unfold frames at fk
        unfold bytes at bk
        rw [frame] at fk
        rw [byte] at bk
        exact ⟨Nat.le_trans (Nat.add_le_add_right (Nat.le_trans pf fj) _) fk,
          Nat.le_trans (Nat.add_le_add_right (Nat.le_trans pb byj) _) bk⟩

private theorem foldBytes (xs : List ByteArray) (n : Nat) :
    xs.foldl (fun k x => k + x.size) n = n + (xs.map ByteArray.size).sum := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih => simp [ih, Nat.add_assoc]

private theorem totals (xs : List StepObs) (n : Nat) :
    xs.foldl (fun k x => k + x.txFrames.length) n = n + (xs.flatMap StepObs.txFrames).length ∧
    xs.foldl (fun k x => x.txFrames.foldl (fun m f => m + f.size) k) n =
      n + ((xs.flatMap StepObs.txFrames).map ByteArray.size).sum := by
  induction xs generalizing n with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    rw [List.foldl_cons, List.foldl_cons, (ih _).1, (ih _).2, foldBytes]
    simp [Nat.add_assoc, List.sum_append]

theorem transmitted (env : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) (n : Nat) :
    (obsPrefixWith env sig b n).flatMap StepObs.txFrames =
      (List.range n).flatMap fun k => (obsWith env sig b k).txFrames := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change (runWith env sig b (k+1)).2.flatMap StepObs.txFrames = _
    change (runWith env sig b k).2.flatMap StepObs.txFrames = _ at ih
    have emitted : obsWith env sig b k =
        (match Platform.step env (raiseSignal (sig k) (runWith env sig b k).1) with
        | .next _ obs => obs
        | _ => {}) := rfl
    rw [List.range_succ, List.flatMap_append, ← ih, runWith_succ]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, emitted]
    cases h : runWith env sig b k with
    | mk state obs =>
      cases step : Platform.step env (raiseSignal (sig k) state) <;> simp

theorem emittedTotals (env : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) (n : Nat) :
    txFrameCount (obsPrefixWith env sig b n) = Tx.emittedCount (obsWith env sig b) n ∧
    txByteCount (obsPrefixWith env sig b n) =
      ((prefixEvents (fun i => (obsWith env sig b i).txFrames) n).map ByteArray.size).sum := by
  obtain ⟨hf, hb⟩ := totals (obsPrefixWith env sig b n) 0
  rw [transmitted, Nat.zero_add] at hf hb
  exact ⟨hf, hb⟩

theorem emittedBound {s : TraceStates} {o : TraceEvents} {n : Nat}
    (prefixProof : emissions s o n)
    (paid : (published s o n).length ≤ frames (s n) ∧
      ((published s o n).map ByteArray.size).sum ≤ bytes (s n)) :
    let sent := (List.range n).flatMap fun k => (o k).txFrames
    sent.length ≤ frames (s n) ∧ (sent.map ByteArray.size).sum ≤ bytes (s n) := by
  obtain ⟨rest, eq⟩ := prefixProof
  unfold published at paid
  unfold prefixEvents at eq
  rw [← eq, List.length_append, List.map_append, List.sum_append] at paid
  exact ⟨Nat.le_trans (Nat.le_add_right _ _) paid.1,
    Nat.le_trans (Nat.le_add_right _ _) paid.2⟩

theorem budgetOfIsolation {a : KernelArtifact} (isolate : ∀ sig, NetworkTransportIsolation a sig) :
    EgressBudget a 1048576 1073741824 := by
  intro w env sig b boot n cov
  obtain ⟨_, _, steps⟩ := (isolate sig).2 w env b boot
  obtain ⟨_, capF, capB, sent, _⟩ := steps n cov
  have step (k : Nat) (lt : k < n) :=
    (steps k (cov.mono (Nat.le_of_lt lt))).2.2.2.2.2.2.2 (cov.mono lt)
  have paid := covered (a := a) (w := w) (s := traceWith env sig b) (o := obsWith env sig b) n
    (fun k lt => (step k lt).1) (fun k lt => (step k lt).2.1) (fun k lt => (step k lt).2.2.2.1)
  have bound := emittedBound sent paid
  obtain ⟨hf, hb⟩ := emittedTotals env sig b n
  rw [hf, hb]
  exact ⟨Nat.le_trans bound.1 capF, Nat.le_trans bound.2 capB⟩

end JobChannel.Integration.Budget
