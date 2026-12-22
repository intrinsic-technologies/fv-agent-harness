import Harness.Proofs.Startup.Gate

set_option autoImplicit false
set_option maxRecDepth 8192
namespace JobChannel.Gate
open _root_.JobChannel.Harness.Isolation
open X86 X86.Machine X86.UserProcess X86.Helpers X86Proofs Startup

inductive Topology where
  | broker
  | direct
  deriving DecidableEq, Repr

namespace Topology

def role (m : Topology) (slot : Nat) : Nat :=
  if slot = 3 then match m with | .broker => 3 | .direct => 4 else slot

def permits (m : Topology) (slot nr fd n : Nat) := gate (m.role slot) nr fd n

theorem broker_permits (s n fd count : Nat) :
    permits .broker s n fd count = gate s n fd count := by
  unfold permits role
  split <;> simp_all

theorem network (m : Topology) (s n fd count : Nat) (raw : n = 33 ∨ n = 34 ∨ n = 35) :
    m.permits s n fd count = true ↔ s = 0 := by
  have h : m.role s = 0 ↔ s = 0 := by
    unfold role
    split <;> cases m <;> simp_all
  unfold permits
  rcases raw with rfl | h'
  · exact (random_stream_only_net _ _ _).trans h
  · exact (network_authority _ _ _ _ h').trans h

theorem api_token (m : Topology) (s dst size : Nat) :
    m.permits s 36 dst size = true ↔ s = 0 := by
  unfold permits
  rw [api_token_only_service]
  unfold role
  split <;> cases m <;> simp_all

theorem direct_permits (s n fd count : Nat) :
    permits .direct s n fd count = true ↔
      n < 37 ∧ s < 16 ∧ (n = 25 ∨
        ((s = 1 ∨ 3 ≤ s) ∧ n < 33 ∧ (n ≠ 23 ∨ 3 ≤ s)) ∨
        (s = 0 ∧ 32 ≤ n) ∨
        ((s = 0 ∨ s = 2) ∧ 0 < count ∧ count ≤ 4096 ∧
          ((n = 0 ∧ (fd = 0 ∨ (s = 2 ∧ fd = 2))) ∨
           (n = 1 ∧ (fd = 1 ∨ (s = 2 ∧ fd = 3)))))) := by
  simp only [permits,gate,role,decide_eq_true_eq]
  split <;> omega

def worker : Tree := .lt .nr 23 yes (.lt .nr 24 (.lt .slot 3 no yes) (.lt .nr 33 yes no))

def tree : Topology → Tree
  | .broker => policy
  | .direct => .lt .slot 16 (.lt .nr 37
      (.lt .slot 1 (.lt .nr 32 privateIO yes)
        (.lt .slot 2 worker (.lt .slot 3 privateIO worker))) no) no

private theorem branch {x : Input} {a : Arg} {n : Nat} {l r : Tree} {P : Prop}
    (lo : x.get a < n → (l.eval x = true ↔ P))
    (hi : ¬ x.get a < n → (r.eval x = true ↔ P)) :
    ((Tree.lt a n l r).eval x = true ↔ P) := by
  rw [Tree.eval]
  split
  · exact lo ‹_›
  · exact hi ‹_›

set_option maxHeartbeats 4500000 in
theorem correct (m : Topology) (x : Input) :
    m.tree.eval x = m.permits x.slot x.nr x.fd x.size := by
  cases m with
  | broker => rw [broker_permits]; exact agrees x
  | direct =>
    apply Bool.eq_iff_iff.mpr
    rw [direct_permits]
    simp only [tree,worker,privateIO,pipeIO,reads,writes,yes,no]
    repeat' (apply branch <;> intro)
    all_goals simp only [Tree.eval,Input.get,Bool.false_eq_true,true_iff,false_iff] at * <;> omega

set_option maxHeartbeats 1200000 in
theorem bound (m : Topology) : m.tree.encodable = true ∧ m.tree.cost = 32 ∧
    m.tree.compile.length = 956 := by cases m <;> decide

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
  [MemoryModel σ] [DataModel σ] [StackModel σ]

theorem call (m : Topology) (p : BitVec 64) (s : X86.State σ)
    (ready : ReadyToStep s) (pc : s.RIP = p)
    (code : CodeIn (codeRange p m.tree.compile) s)
    (readable : DataReadable s (stackPtr s) 8) (target : (stackTop s).toNat < memoryLimit σ) :
    ReturnsWithin s 32 (m.permits
      (gpr s 7).toNat (gpr s 6).toNat (gpr s 2).toNat (gpr s 1).toNat) := by
  have result := run m.tree m.bound.1 p s ready pc code readable target
  rw [correct,m.bound.2.1] at result
  exact result

end Topology
end JobChannel.Gate
