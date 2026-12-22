import Harness.Spec.Channel.Harness.Isolation

set_option autoImplicit false
namespace JobChannel.Gate
open _root_.JobChannel.Harness.Isolation

inductive Arg where
  | slot | nr | fd | size
  deriving Repr, DecidableEq

structure Input where
  slot : Nat
  nr : Nat
  fd : Nat
  size : Nat

def Input.get (x : Input) : Arg → Nat
  | .slot => x.slot
  | .nr => x.nr
  | .fd => x.fd
  | .size => x.size

inductive Tree where
  | done (answer : Bool)
  | lt (arg : Arg) (value : Nat) (below other : Tree)

def Tree.eval (x : Input) : Tree → Bool
  | .done b => b
  | .lt a n l r => if x.get a < n then l.eval x else r.eval x

def Tree.cost : Tree → Nat
  | .done _ => 2
  | .lt _ _ l r => 2 + max l.cost r.cost

abbrev yes := Tree.done true
abbrev no := Tree.done false

def reads : Tree :=
  .lt .fd 1 yes (.lt .fd 2 no (.lt .fd 3 (.lt .slot 1 no yes)
    (.lt .fd 4 no (.lt .fd 5 (.lt .slot 3 no yes) no))))

def writes : Tree :=
  .lt .fd 1 no (.lt .fd 2 yes (.lt .fd 3 no (.lt .fd 4 (.lt .slot 1 no yes) no)))

def pipeIO : Tree :=
  .lt .size 1 no (.lt .size 4097 (.lt .nr 1 reads (.lt .nr 2 writes no)) no)

def privateIO : Tree := .lt .nr 25 pipeIO (.lt .nr 26 yes no)

def tools : Tree := .lt .nr 23 yes (.lt .nr 24 (.lt .slot 4 no yes) (.lt .nr 33 yes no))

def policy : Tree :=
  .lt .slot 16 (.lt .nr 37
    (.lt .slot 1 (.lt .nr 32 privateIO yes)
      (.lt .slot 2 tools (.lt .slot 4 privateIO tools))) no) no

private theorem branch {x : Input} {a : Arg} {n : Nat} {l r : Tree} {P : Prop}
    (lo : x.get a < n → (l.eval x = true ↔ P))
    (hi : ¬ x.get a < n → (r.eval x = true ↔ P)) :
    ((Tree.lt a n l r).eval x = true ↔ P) := by
  rw [Tree.eval]
  split
  · exact lo ‹_›
  · exact hi ‹_›

set_option maxHeartbeats 4500000 in
theorem agrees (x : Input) :
    policy.eval x = gate x.slot x.nr x.fd x.size := by
  apply Bool.eq_iff_iff.mpr
  simp only [policy,tools,privateIO,pipeIO,reads,writes,yes,no,gate,decide_eq_true_eq]
  repeat' (apply branch <;> intro)
  all_goals simp only [Tree.eval,Input.get,Bool.false_eq_true,true_iff,false_iff] at * <;> omega

end JobChannel.Gate
