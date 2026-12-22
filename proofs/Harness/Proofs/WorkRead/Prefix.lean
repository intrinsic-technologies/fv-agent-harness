import Harness.Proofs.WorkRead.Spec

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.WorkRead
open _root_.JobChannel.Harness
open Harness.Proofs.ProcessWorkspace
open Harness.Spec.Headline.ToolIO
open Workspace (Choices Request Attempt)

variable {r : KernelRun} {k n i m : Nat} {a : Tools.Action} {x : Row}
  {xs : List Row} {ok : Bool}

def opening (a : Tools.Action) (ok : Bool) : Attempt :=
  ⟨.openFile 2 (Workspace.work a.first) {} 0, ok⟩

def reading (ok : Bool) : Attempt := ⟨.read 2 8192, ok⟩
def closing (ok : Bool) : Attempt := ⟨.close 2, ok⟩

abbrev Matching (r : KernelRun) (k n i : Nat) (xs : List Row) (as : List Attempt) : Prop :=
  Matches r k (k+n) (i+1 < (frames r k n).length) xs (as.map (.direct i))

def Opened (r : KernelRun) (k n i : Nat) (a : Tools.Action) (xs : List Row) (m : Nat) : Prop :=
  ∀ {ys bs}, Matching r k n i ys bs →
    Matching r k n i (xs ++ ys) (opening a true :: (List.replicate m (reading true) ++ bs))

theorem opened (h : Receipt r k (k+n) x (.direct i (opening a true))) :
    Opened r k n i a [x] 0 := by
  intro ys bs rest
  exact .cons h rest

theorem Opened.more (h : Opened r k n i a xs m)
    (step : Receipt r k (k+n) x (.direct i (reading true))) :
    Opened r k n i a (xs ++ [x]) (m+1) := by
  intro ys bs rest
  have more : Matching r k n i (x :: ys) (reading true :: bs) := .cons step rest
  rw [List.append_assoc, List.singleton_append, List.replicate_succ', List.append_assoc,
    List.singleton_append]
  exact h more

def lastReads (ok : Bool) : List Attempt := if ok then [] else [reading false]

def Closing (r : KernelRun) (k n i : Nat) (a : Tools.Action) (xs : List Row) (m : Nat)
    (ok : Bool) : Prop :=
  ∀ {ys bs}, Matching r k n i ys bs →
    Matching r k n i (xs ++ ys)
      (opening a true :: (List.replicate m (reading true) ++ lastReads ok ++ bs))

theorem Opened.done (h : Opened r k n i a xs m) : Closing r k n i a xs m true := by
  intro ys bs rest
  rw [show lastReads true = [] by rfl,List.append_nil]
  exact h rest

theorem Opened.error (h : Opened r k n i a xs m)
    (step : Receipt r k (k+n) x (.direct i (reading false))) :
    Closing r k n i a (xs ++ [x]) m false := by
  intro ys bs rest
  have more : Matching r k n i (x :: ys) (reading false :: bs) := .cons step rest
  rw [List.append_assoc, List.singleton_append, List.append_assoc]
  exact h more

theorem beforeOpen (cut : rows r k n (i+1) = [])
    (last : ¬ i+1 < (frames r k n).length) (a : Tools.Action) :
    Invocation r k n i a := by
  refine ⟨{},?_⟩
  rw [cut]
  exact .nil (fun h => (last h).elim)

theorem denied (tool : a.tool = .readFile)
    (h : Receipt r k (k+n) x (.direct i (opening a false)))
    (seen : rows r k n (i+1) = [x]) : Invocation r k n i a := by
  refine ⟨{opened := false},?_⟩
  rw [seen, Workspace.invoke, tool]
  exact .cons h (.nil (fun _ => rfl))

theorem Closing.finish {closed : Bool} {ys : List Row}
    (h : Closing r k n i a xs m ok) (tool : a.tool = .readFile)
    (tail : Matching r k n i ys [closing closed])
    (seen : rows r k n (i+1) = xs ++ ys) :
    Invocation r k n i a := by
  refine ⟨{reads := m, success := ok, closed := closed},?_⟩
  rw [seen, Workspace.invoke, tool]
  exact h tail

theorem Closing.closed {closed : Bool} (h : Closing r k n i a xs m ok)
    (tool : a.tool = .readFile) (step : Receipt r k (k+n) x (.direct i (closing closed)))
    (seen : rows r k n (i+1) = xs ++ [x]) : Invocation r k n i a :=
  h.finish (closed := closed) tool (.cons step (.nil (fun _ => rfl))) seen

theorem Closing.cut (h : Closing r k n i a xs m ok)
    (tool : a.tool = .readFile) (seen : rows r k n (i+1) = xs)
    (last : ¬ i+1 < (frames r k n).length) : Invocation r k n i a :=
  h.finish (ys := []) (closed := true) tool (.nil (fun more => (last more).elim))
    (by rw [List.append_nil,seen])

end JobChannel.HTTPS.Agent.WorkRead
