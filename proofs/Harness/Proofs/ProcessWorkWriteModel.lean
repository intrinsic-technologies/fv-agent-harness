import Harness.Proofs.ProcessWorkWriteReplay
import Harness.Proofs.ProcessWorkWriteCounts

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace Harness.Proofs.ProcessWorkWrite

open Harness.Spec.Headline JobChannel.HTTPS.Agent JobChannel.Harness
open JobChannel (Bytes)
open ProcessWorkspace
open Workspace (Attempt Choices writeFull)

variable {r : KernelRun} {k n i o j m : Nat} {a : Tools.Action}
  {x : Attempt} {xs : List Attempt} {es middle : List ResultIO.Event} {e first : ResultIO.Event}
  {bs : Bytes} {value : Int}

def Noted (r : KernelRun) (k n i j : Nat) (x : Attempt) : Prop :=
  Receipt r k (k+n) (j,1) (.direct i x)

structure Aligned (r : KernelRun) (k n i : Nat) (es : List ResultIO.Event)
    (xs : List Attempt) : Prop where
  events : ∀ {tail ys}, Events r k n tail ys → Events r k n (es ++ tail) (xs ++ ys)
  rows : ∀ {full tail ys}, Matches r k (k+n) full tail ys →
    Matches r k (k+n) full (eventRows es ++ tail) (xs.map (.direct i) ++ ys)

theorem single (note : Noted r k n i e.issue x) (event : EventAt r k n e x) :
    Aligned r k n i [e] [x] :=
  ⟨fun more => .cons event more,fun more => .cons note more⟩

theorem Aligned.push (h : Aligned r k n i es xs)
    (note : Noted r k n i e.issue x) (event : EventAt r k n e x) :
    Aligned r k n i (es ++ [e]) (xs ++ [x]) := by
  constructor
  · intro tail ys more
    rw [List.append_assoc,List.append_assoc]
    exact h.events (.cons event more)
  · intro full tail ys more
    simp only [eventRows,List.map_append,List.append_assoc,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append]
    exact h.rows (.cons note more)

theorem Aligned.cut {ys : List Attempt} {c : Choices} (h : Aligned r k n i es xs)
    (model : Workspace.invoke a c = xs ++ ys) :
    CoveredRows r k n i a (eventRows es) False := by
  refine ⟨c,?_⟩
  rw [model,List.map_append]
  simpa only [List.append_nil] using h.rows
    (show Matches r k (k+n) False [] (ys.map (.direct i)) from .nil False.elim)

theorem Aligned.pending {ys : List Attempt} {c : Choices} (h : Aligned r k n i es xs)
    (model : Workspace.invoke a c = xs ++ x :: ys) (note : Noted r k n i j x) :
    CoveredRows r k n i a (eventRows es ++ [(j,1)]) False := by
  refine ⟨c,?_⟩
  rw [model,List.map_append,List.map_cons]
  exact h.rows (.cons note (.nil False.elim))

theorem Aligned.complete {c : Choices} (h : Aligned r k n i es xs)
    (model : Workspace.invoke a c = xs) :
    Events r k n es (Workspace.invoke a c) ∧ CoveredRows r k n i a (eventRows es) True := by
  constructor
  · rw [model]
    simpa only [List.append_nil] using h.events .nil
  · refine ⟨c,?_⟩
    rw [model]
    simpa only [List.append_nil] using h.rows
      (show Matches r k (k+n) True [] [] from .nil (fun _ => rfl))

theorem invokeOpen (tool : a.tool = .writeFile) (ok : Bool) :
    Workspace.invoke a {opened := ok} =
      opening a ok :: (if ok then (writeFull a.value []).1 ++ [⟨.close 2,true⟩] else []) := by
  simp only [Workspace.invoke,tool] <;> rfl

theorem invokeWrites (tool : a.tool = .writeFile) (ns : List Nat) (ok : Bool) :
    Workspace.invoke a {chunks := ns,closed := ok} =
      opening a true :: ((writeFull a.value ns).1 ++ [⟨.close 2,ok⟩]) := by
  simp only [Workspace.invoke,tool] <;> rfl

theorem failedChunk (nz : bs ≠ []) :
    writeFull bs [] = ([chunk bs 0],false) := by
  rw [writeFull,List.isEmpty_eq_false_iff.mpr nz,ite_eq_right (by decide : false ≠ true)] <;> rfl

theorem nextChunk (nz : bs ≠ []) (pos : 0 < m) (le : m ≤ count bs) (ns : List Nat) :
    writeFull bs (m :: ns) =
      (chunk bs m :: (writeFull (bs.drop m) ns).1,(writeFull (bs.drop m) ns).2) := by
  rw [writeFull,List.isEmpty_eq_false_iff.mpr nz,ite_eq_right (by decide : false ≠ true),
    ite_eq_left ⟨pos,le⟩]
  simp only [chunk,decide_eq_true pos]

def Progress (r : KernelRun) (k n i : Nat) (a : Tools.Action)
    (es : List ResultIO.Event) (o : Nat) : Prop :=
  ∃ xs ns, Aligned r k n i es (opening a true :: xs) ∧
    ∀ todo, writeFull a.value (ns ++ todo) =
      (xs ++ (writeFull (a.value.drop o) todo).1,(writeFull (a.value.drop o) todo).2)

theorem beginWrites (note : Noted r k n i first.issue (opening a true))
    (event : EventAt r k n first (opening a true)) :
    Progress r k n i a [first] 0 := by
  refine ⟨[],[],single note event,?_⟩
  intro todo
  rw [List.nil_append,List.nil_append,List.drop_zero]

theorem Progress.step (h : Progress r k n i a es o) (nz : a.value.drop o ≠ [])
    (pos : 0 < m) (le : m ≤ count (a.value.drop o))
    (note : Noted r k n i e.issue (chunk (a.value.drop o) m))
    (event : EventAt r k n e (chunk (a.value.drop o) m)) :
    Progress r k n i a (es ++ [e]) (o+m) := by
  obtain ⟨xs,ns,aligned,model⟩ := h
  refine ⟨xs ++ [chunk (a.value.drop o) m],ns ++ [m],aligned.push note event,?_⟩
  intro todo
  rw [List.append_assoc,List.singleton_append,model,nextChunk nz pos le,List.drop_drop,
    List.append_assoc,List.singleton_append]

theorem Progress.cut (h : Progress r k n i a es o) (tool : a.tool = .writeFile) :
    CoveredRows r k n i a (eventRows es) False := by
  obtain ⟨xs,ns,aligned,model⟩ := h
  have out := model []
  rw [List.append_nil] at out
  apply aligned.cut (c := {chunks := ns})
    (ys := (writeFull (a.value.drop o) []).1 ++ [⟨.close 2,true⟩])
  rw [invokeWrites tool ns true,out,List.cons_append]
  simp only [List.append_assoc]

theorem Progress.pending (h : Progress r k n i a es o) (tool : a.tool = .writeFile)
    (nz : a.value.drop o ≠ []) (le : m ≤ count (a.value.drop o))
    (note : Noted r k n i j (chunk (a.value.drop o) m)) :
    CoveredRows r k n i a (eventRows es ++ [(j,1)]) False := by
  obtain ⟨xs,ns,aligned,model⟩ := h
  obtain ⟨cs,ys,eq⟩ : ∃ cs ys, (writeFull a.value cs).1 = xs ++ chunk (a.value.drop o) m :: ys := by
    cases Nat.eq_zero_or_pos m with
    | inl z =>
      subst m
      refine ⟨ns ++ [],[],?_⟩
      rw [model,failedChunk nz]
    | inr pos =>
      refine ⟨ns ++ [m],(writeFull ((a.value.drop o).drop m) []).1,?_⟩
      rw [model,nextChunk nz pos le]
  refine aligned.pending (c := {chunks := cs}) (ys := ys ++ [⟨.close 2,true⟩]) ?_ note
  rw [invokeWrites tool cs true,eq]
  simp only [List.cons_append,List.append_assoc]

def Completed (r : KernelRun) (k n i : Nat) (a : Tools.Action)
    (first : ResultIO.Event) (middle : List ResultIO.Event) (value : Int) : Prop :=
  ∃ ns, Aligned r k n i (first :: middle) (opening a true :: (writeFull a.value ns).1) ∧
    value = writeResult r a {chunks := ns} middle ∧
    (value < 0 ∨ value = a.value.length)

theorem Progress.success (h : Progress r k n i a (first :: middle) a.value.length) :
    Completed r k n i a first middle a.value.length := by
  obtain ⟨xs,ns,aligned,model⟩ := h
  have out := model []
  rw [List.append_nil,List.drop_length] at out
  have final : writeFull a.value ns = (xs,true) := by
    simpa only [show writeFull [] [] = ([],true) from rfl,List.append_nil] using out
  refine ⟨ns,by rw [final]; exact aligned,?_,.inr rfl⟩
  simp [writeResult,final]

theorem Progress.failure (h : Progress r k n i a (first :: middle) o)
    (nz : a.value.drop o ≠ []) (note : Noted r k n i e.issue (chunk (a.value.drop o) 0))
    (event : EventAt r k n e (chunk (a.value.drop o) 0)) (neg : e.code r < 0) :
    Completed r k n i a first (middle ++ [e]) (e.code r) := by
  obtain ⟨xs,ns,aligned,model⟩ := h
  have out := model []
  rw [List.append_nil,failedChunk nz] at out
  refine ⟨ns,by rw [out]; exact aligned.push note event,?_,.inl neg⟩
  simp [writeResult,out]

theorem Completed.cut (h : Completed r k n i a first middle value) (tool : a.tool = .writeFile) :
    CoveredRows r k n i a (eventRows (first :: middle)) False := by
  obtain ⟨ns,aligned,_⟩ := h
  exact aligned.cut (ys := [⟨.close 2,true⟩]) (invokeWrites tool ns true)

theorem Completed.pending {ok : Bool} (h : Completed r k n i a first middle value)
    (tool : a.tool = .writeFile) (note : Noted r k n i j ⟨.close 2,ok⟩) :
    CoveredRows r k n i a (eventRows (first :: middle) ++ [(j,1)]) False := by
  obtain ⟨ns,aligned,_⟩ := h
  exact aligned.pending (ys := []) (invokeWrites tool ns ok) note

end Harness.Proofs.ProcessWorkWrite
