import Harness.Proofs.ProcessResultsPipe
import Harness.Proofs.ProcessToolsFrames

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ProcessResults
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Attribution BytesAt Call PipeHistory nr)
open _root_.JobChannel.Harness Harness.Spec.Headline Harness.Spec.Runtime

variable {α : Type} {reply : Frame → α → Frame} {source : Nat → Frame → α → Prop}
    {r : KernelRun} {k n j : Nat} {who : Attribution}
    {rows : List (Frame × α)} {f : Frame} {o : α} {xs : Bytes}

def answers (reply : Frame → α → Frame) (rows : List (Frame × α)) : Bytes :=
  stream (rows.map fun (f,o) => reply f o)

def Sources (source : Nat → Frame → α → Prop) (rows : List (Frame × α)) : Prop :=
  ∀ i f o, rows[i]? = some (f,o) → source i f o

theorem Sources.snoc (h : Sources source rows) (last : source rows.length f o) :
    Sources source (rows ++ [(f,o)]) := by
  intro i g p atIndex
  by_cases lt : i < rows.length
  · rw [List.getElem?_append_left lt] at atIndex
    exact h _ _ _ atIndex
  have hi := List.getElem?_eq_some_iff.mp atIndex
  have size := hi.choose
  rw [List.length_append,List.length_singleton] at size
  obtain rfl : i = rows.length := by omega
  rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self] at atIndex
  cases atIndex
  exact last

def HasHistory (r : KernelRun) (k n : Nat) (reply : Frame → α → Frame)
    (source : Nat → Frame → α → Prop) (out : Bytes) : Prop :=
  ∃ rows : List (Frame × α), rows.map Prod.fst <+: ToolIO.frames r k n ∧
    Sources source rows ∧ out <+: answers reply rows ∧
    ∀ i < rows.length, (answers reply (rows.take i)).length < out.length

theorem answers_snoc :
    answers reply (rows ++ [(f,o)]) = answers reply rows ++ (reply f o).bytes := by
  simp only [answers,List.map_append,List.map_cons,List.map_nil,stream,
    List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]

private theorem size_take (reply : Frame → α → Frame) (rows : List (Frame × α)) (i : Nat) :
    (answers reply (rows.take i)).length ≤ (answers reply rows).length := by
  have eq : answers reply rows = answers reply (rows.take i) ++ answers reply (rows.drop i) := by
    conv => lhs; rw [← List.take_append_drop i rows]
    rw [answers,List.map_append,stream,List.flatMap_append]
    rfl
  rw [eq,List.length_append]
  exact Nat.le_add_right _ _

structure Offer (r : KernelRun) (k j : Nat) (reply : Frame → α → Frame)
    (source : Nat → Frame → α → Prop) (rows : List (Frame × α)) (f : Frame) (o : α)
    (before xs : Bytes) : Prop where
  commands : rows.map Prod.fst ++ [f] = ToolIO.frames r k (j-k)
  previous : Sources source rows
  current : source rows.length f o
  sent : Pipes.sent r k (j-k) .result = answers reply rows ++ before
  next : before ++ xs <+: (reply f o).bytes
  nonempty : xs ≠ []
  length : xs.length = min (r.state j).cpu.GPR[2].toNat ProcessView.Rings.capacity
  buffer : BytesAt (r.state j) 1 (r.state j).cpu.GPR[6].toNat xs

theorem Offer.history {before : Bytes}
    (offer : Offer r k j reply source rows f o before xs) (bound : j ≤ k+n) :
    HasHistory r k n reply source (Pipes.sent r k (j-k) .result ++ xs) := by
  refine ⟨rows ++ [(f,o)],?_,offer.previous.snoc offer.current,?_,?_⟩
  · rw [List.map_append,List.map_singleton,offer.commands]
    exact ProcessTools.frames_mono r k (by omega)
  · obtain ⟨extra,eq⟩ := offer.next
    refine ⟨extra,?_⟩
    rw [answers_snoc,offer.sent,List.append_assoc,List.append_assoc,← List.append_assoc before xs extra,eq]
  · intro i hi
    rw [List.length_append,List.length_singleton] at hi
    rw [List.take_append_of_le_length (by omega),offer.sent,List.length_append,List.length_append]
    have := size_take reply rows i
    have := List.length_pos_iff.mpr offer.nonempty
    omega

theorem series (kernel : Kernel) (cov : r.Covered (k+n))
    (history : PipeHistory who large r.state k (k+n))
    (writes : ∀ j, k ≤ j → j < k+n → Call large r.state 1 j →
      ProcessView.Endpoint r.state 1 j resultPipe true → nr r.state j = 1 ∨ nr r.state j = 3 →
      Published r k n j → nr r.state j = 1 ∧ ∃ rows f o before xs, Offer r k j reply source rows f o before xs) :
    HasHistory r k n reply source (Pipes.sent r k n .result) := by
  apply at_commit kernel cov history
  · exact ⟨[],by simp,(fun i f o h => by cases i <;> cases h),by simp,by simp⟩
  intro j lo hi call ep op committed
  obtain ⟨scalar,rows,f,o,before,xs,offer⟩ := writes j lo hi call ep op committed
  refine ⟨scalar,?_⟩
  intro ys len data
  have eq : ys = xs := copied_eq (r := r) (j := j) (t := j) (data := ys) ⟨len,data⟩ offer.length offer.buffer
  rw [eq]
  exact offer.history (Nat.le_of_lt hi)

end JobChannel.HTTPS.Agent.ProcessResults
