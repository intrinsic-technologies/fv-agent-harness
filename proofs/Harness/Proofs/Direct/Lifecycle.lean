import Harness.Proofs.Direct.Roles

set_option autoImplicit false
namespace JobChannel.HTTPS
open _root_.JobChannel.Harness.Isolation
open Gate (Topology)

def caller : Operation → Nat
  | .allocate s .. | .dup s .. | .flag s .. | .close s .. |
    .fork s .. | .exec s | .exit s => s

def number : Operation → Nat
  | .allocate .. => 4
  | .close .. => 5
  | .fork .. => 22
  | .exec .. => 23
  | .exit .. => 25
  | .dup .. => 28
  | .flag .. => 29

def mutate (d : Table) : Operation → Table
  | .fork s i => replace d (3+i) fun k => keep (d s k) false
  | op => Harness.Isolation.step d op

theorem Separated.replace {d : Table} (h : Separated d) {s : Nat} {f : Fds}
    (ok : ∀ k, Owned s (f k)) : Separated (Harness.Isolation.replace d s f) := by
  intro r k
  simp only [Harness.Isolation.replace]
  split
  · subst r; exact ok k
  · exact h _ _

structure State where
  active : Nat → Bool
  fds : Table

def lifecycle (a : Nat → Bool) : Operation → Nat → Bool
  | .exit s => fun k => if k = s then false else a k
  | .fork _ i => fun k => if k = 3+i then true else a k
  | _ => a

def authorized (d : State) (op : Operation) : Bool :=
  d.active (caller op) && Topology.direct.permits (caller op) (number op) 0 0 &&
    match op with
    | .fork _ i => decide (3+i < 16) && !(d.active (3+i))
    | _ => true

def advance (d : State) (op : Operation) : State :=
  if authorized d op then ⟨lifecycle d.active op, mutate d.fds op⟩ else d

theorem reserved {d : State} {op : Operation} (ok : authorized d op = true)
    {s : Nat} (fixed : s = 0 ∨ s = 2) (atSlot : s = caller op) : op = .exit s := by
  have permit := (Topology.direct_permits _ _ _ _).mp
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ok).1).2
  subst s
  cases op <;> simp only [caller, number] at * <;> first | rfl | omega

theorem original {d : State} {op : Operation} {s : Nat} (initial : s < 3)
    (live : (advance d op).active s = true) : d.active s = true := by
  unfold advance at live
  split at live
  · have far : ∀ i, s ≠ 3+i := by omega
    cases op <;> simp [lifecycle,far] at live <;> first | exact live | exact live.2
  · exact live

end JobChannel.HTTPS
