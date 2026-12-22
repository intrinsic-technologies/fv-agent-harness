import Harness.Spec.Channel.Harness.Isolation

set_option autoImplicit false

namespace JobChannel.HTTPS
open _root_.JobChannel.Harness.Isolation

def owner : End → Option Nat
  | .read .request | .write .reply => some 0
  | .read .command | .write .result => some 1
  | .read .reply | .write .request | .read .result | .write .command => some 2
  | _ => none

def port : Nat → Nat → Option End
  | 0, 0 => some (.read .request)
  | 0, 1 => some (.write .reply)
  | 1, 0 => some (.read .command)
  | 1, 1 => some (.write .result)
  | 2, 0 => some (.read .reply)
  | 2, 1 => some (.write .request)
  | 2, 2 => some (.read .result)
  | 2, 3 => some (.write .command)
  | _, _ => none

/-- One-based open-file indices, as stored in the per-process descriptor. -/
def fdAt : Nat → Nat → Nat
  | 0,0 => 1 | 0,1 => 4
  | 1,0 => 5 | 1,1 => 8
  | 2,0 => 3 | 2,1 => 2 | 2,2 => 7 | 2,3 => 6
  | _,_ => 0

def flagsAt (s fd : Nat) := if fdAt s fd = 0 then 0 else 2

structure OpenFile where
  refs : Nat
  kind : Nat
  object : Nat
  mode : Nat
  deriving DecidableEq

def fileAt (i : Nat) : OpenFile :=
  if i < 8 then ⟨1, 3+i%2, i/2, i%2⟩ else ⟨0, 0, 0, 0⟩

def flowAt : Nat → Option Flow
  | 0 => some .request
  | 1 => some .reply
  | 2 => some .command
  | 3 => some .result
  | _ => none

def resolve (index flags : Nat) : Option Handle := do
  guard (index ≠ 0)
  let f := fileAt (index-1)
  guard (f.refs ≠ 0)
  let flow ← flowAt f.object
  let endpoint ← match f.kind with
    | 3 => some (End.read flow)
    | 4 => some (End.write flow)
    | _ => none
  return ⟨some endpoint, flags &&& 2 != 0, flags &&& 1 != 0⟩

def handoff : Table := fun s fd => resolve (fdAt s fd) (flagsAt s fd)

def marked (e : End) : Handle := ⟨some e, true, false⟩

def Owned (s : Nat) (h : Option Handle) : Prop :=
  ∀ d, h = some d → ∀ e, d.endpoint = some e → d.kernel = true ∧ owner e = some s

def Separated (d : Table) : Prop := ∀ s fd, Owned s (d s fd)

end JobChannel.HTTPS
