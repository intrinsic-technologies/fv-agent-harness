import Harness.Spec.Channel.Protocol

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Broker
abbrev Word32 := BitVec 32

inductive Action
  | input
  | protect (turn : Nat) (n : Word32)
  | send
  | receive (turn : Nat)
  | authenticate
  | size
  | deliver (n : Word32)
  deriving DecidableEq, Repr

inductive Program
  | finish (failed : Bool)
  | invoke (op : Action) (next : Word32 → Program)

def bit (b : Bool) : Word32 := if b then 1 else 0

def delivered (covered failed : Bool) (k : Bool → Bool → Program) (v : Word32) : Program :=
  if v = 0 then
    if covered then k true true else .finish true
  else k false failed

def inspected (covered live failed : Bool) (k : Bool → Bool → Program) (v : Word32) : Program :=
  if v.msb then .finish true
  else if v = 0 then k true (live || failed)
  else if live then .invoke (.deliver v) (delivered covered failed k)
  else .finish true

def accepted (covered live failed : Bool) (k : Bool → Bool → Program) (v : Word32) : Program :=
  if v = 0 then .finish true else .invoke .size (inspected covered live failed k)

def received (covered live failed : Bool) (k : Bool → Bool → Program) (v : Word32) : Program :=
  if v = 0 then .finish true else .invoke .authenticate (accepted covered live failed k)

def sent (covered live failed : Bool) (k : Bool → Bool → Program)
    (i : Nat) (v : Word32) : Program :=
  if v = 0 then .finish true else .invoke (.receive i) (received covered live failed k)

def exchange (covered live failed : Bool) (k : Bool → Bool → Program)
    (i : Nat) (n : Word32) : Program :=
  .invoke (.protect i n) fun _ => .invoke .send (sent covered live failed k i)

def selected (covered failed : Bool) (k : Bool → Bool → Program) (i : Nat) (v : Word32) :
    Program :=
  if v.toInt ≤ 0 then
    if covered then exchange covered false (v != 0) k i 0
    else .finish (v != 0)
  else exchange covered true failed k i v

def turn (covered draining failed : Bool) (k : Bool → Bool → Program) (i : Nat) : Program :=
  if draining then exchange covered false failed k i 0
  else .invoke .input (selected covered failed k i)

def turns (covered : Bool) : Nat → Nat → Bool → Bool → Program
  | 0, _, _, failed => .finish failed
  | left+1, i, draining, failed =>
      turn covered draining failed (turns covered left (i+1)) i

def drive (cap : Nat) (covered : Bool) := turns covered cap 0 false false

structure Event where
  op : Action
  result : Word32
  deriving DecidableEq, Repr

inductive Prefix : Program → List Event → Program → Prop
  | nil (p) : Prefix p [] p
  | cons {a : Action} {k : Word32 → Program} {v : Word32} {es p} :
      Prefix (k v) es p → Prefix (.invoke a k) (⟨a,v⟩ :: es) p

theorem Prefix.append {p q r : Program} {xs ys : List Event}
    (l : Prefix p xs q) (t : Prefix q ys r) : Prefix p (xs++ys) r := by
  induction l with
  | nil => exact t
  | cons _ ih => exact .cons (ih t)

end JobChannel.Broker
