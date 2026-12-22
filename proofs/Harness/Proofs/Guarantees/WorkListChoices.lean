import Harness.Proofs.Guarantees.WorkListSpec

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace Harness.Proofs.ProcessWorkspace.WorkList
open JobChannel.HTTPS.Agent JobChannel.Harness Harness.Spec.Headline
open Workspace (Choices Request)

variable {r : KernelRun} {k n i j : Nat} {a : Tools.Action} {xs : List Row} {ok : Bool}

def opening (i : Nat) (a : Tools.Action) (ok : Bool) : Request :=
  .direct i ⟨.openFile 2 (Workspace.work a.first) {} 0, ok⟩

def readDir (i : Nat) (ok : Bool) : Request := .direct i ⟨.listDir 2, ok⟩
def closing (i : Nat) (ok : Bool) : Request := .direct i ⟨.close 2, ok⟩

def Consumes (r : KernelRun) (k n i : Nat) (xs : List Row) (qs : List Request) : Prop :=
  ∀ ys rest,
    Matches r k (k+n) (i+1 < (ToolIO.frames r k n).length) ys rest →
    Matches r k (k+n) (i+1 < (ToolIO.frames r k n).length) (xs ++ ys) (qs ++ rest)

theorem Consumes.snoc {qs : List Request} {q : Request}
    (used : Consumes r k n i xs qs) (recpt : Receipt r k (k+n) (j,1) q) :
    Consumes r k n i (xs ++ [(j,1)]) (qs ++ [q]) := by
  intro ys rest tail
  rw [List.append_assoc,List.append_assoc]
  exact used _ _ (.cons recpt tail)

def Loop (r : KernelRun) (k n i : Nat) (a : Tools.Action) (xs : List Row) : Prop :=
  ∃ d, Consumes r k n i xs (opening i a true :: List.replicate d (readDir i true))

def BeforeClose (r : KernelRun) (k n i : Nat) (a : Tools.Action) (xs : List Row) : Prop :=
  ∃ (d : Nat) (success : Bool), Consumes r k n i xs (opening i a true ::
    (List.replicate d (readDir i true) ++ (if success then [] else [readDir i false])))

theorem started (recpt : Receipt r k (k+n) (j,1) (opening i a true)) :
    Loop r k n i a [(j,1)] :=
  ⟨0,fun _ _ tail => .cons recpt tail⟩

theorem Loop.more (running : Loop r k n i a xs)
    (recpt : Receipt r k (k+n) (j,1) (readDir i true)) :
    Loop r k n i a (xs ++ [(j,1)]) := by
  obtain ⟨d,used⟩ := running
  refine ⟨d+1,?_⟩
  rw [List.replicate_succ']
  exact used.snoc recpt

theorem Loop.last (running : Loop r k n i a xs)
    (recpt : Receipt r k (k+n) (j,1) (readDir i ok)) :
    BeforeClose r k n i a (xs ++ [(j,1)]) := by
  cases ok with
  | true =>
    obtain ⟨d,used⟩ := running.more recpt
    exact ⟨d,true,by simpa only [↓reduceIte,List.append_nil] using used⟩
  | false =>
    obtain ⟨d,used⟩ := running
    exact ⟨d,false,used.snoc recpt⟩

theorem notStarted (rd : rows r k n (i+1) = []) (cut : ¬ (i+1 < (ToolIO.frames r k n).length)) :
    Invocation r k n i a := by
  refine ⟨{},?_⟩
  rw [rd]
  exact .nil fun h => (cut h).elim

theorem denied (dir : a.tool = .listDir)
    (recpt : Receipt r k (k+n) (j,1) (opening i a false))
    (rd : rows r k n (i+1) = [(j,1)]) : Invocation r k n i a := by
  refine ⟨{ opened := false },?_⟩
  rw [rd]
  simp only [Workspace.invoke,dir,Workspace.browse,Bool.false_eq_true,↓reduceIte,List.map_cons,List.map_nil]
  exact .cons recpt (.nil fun _ => rfl)

private theorem requests (dir : a.tool = .listDir) (d : Nat) (success closed : Bool) :
    (Workspace.invoke a { reads := d, success := success, closed := closed }).map (.direct i) =
      opening i a true :: ((List.replicate d (readDir i true) ++
        (if success then [] else [readDir i false])) ++ [closing i closed]) := by
  cases success <;> simp [Workspace.invoke,dir,Workspace.browse,opening,readDir,closing]

theorem Loop.stopped (running : Loop r k n i a xs) (dir : a.tool = .listDir)
    (rd : rows r k n (i+1) = xs) (cut : ¬ (i+1 < (ToolIO.frames r k n).length)) :
    Invocation r k n i a := by
  obtain ⟨d,used⟩ := running
  refine ⟨{reads := d},?_⟩
  rw [rd,requests dir]
  have tail := used [] [closing i true] (.nil fun h => (cut h).elim)
  simpa only [List.append_nil,List.cons_append,↓reduceIte] using tail

theorem BeforeClose.stopped (running : BeforeClose r k n i a xs) (dir : a.tool = .listDir)
    (rd : rows r k n (i+1) = xs) (cut : ¬ (i+1 < (ToolIO.frames r k n).length)) :
    Invocation r k n i a := by
  obtain ⟨d,success,used⟩ := running
  refine ⟨{reads := d, success := success},?_⟩
  rw [rd,requests dir]
  have tail := used [] [closing i true] (.nil fun h => (cut h).elim)
  simpa only [List.append_nil,List.cons_append] using tail

theorem BeforeClose.closed (running : BeforeClose r k n i a xs) (dir : a.tool = .listDir)
    (recpt : Receipt r k (k+n) (j,1) (closing i ok))
    (rd : rows r k n (i+1) = xs ++ [(j,1)]) :
    Invocation r k n i a := by
  obtain ⟨d,success,used⟩ := running
  refine ⟨{reads := d, success := success, closed := ok},?_⟩
  rw [rd,requests dir]
  exact used _ _ (.cons recpt (.nil fun _ => rfl))

end Harness.Proofs.ProcessWorkspace.WorkList
