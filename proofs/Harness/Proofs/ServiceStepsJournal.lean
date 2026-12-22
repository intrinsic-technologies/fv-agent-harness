import Harness.Spec.Service.Main
import Harness.Proofs.ServiceStepsFlow
import Harness.Proofs.ServiceHistoryMatch
import Harness.Proofs.ServiceHistoryReply
import Harness.Spec.Service.MainHeader
import Harness.Proofs.PipeCallEvents

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Main
open _root_.JobChannel.Harness Disclosure
open Pipes (Tape)

variable {decode : History.Decoder} {key : Option Bytes}
  {i j k n : Nat} {pc next last : Cursor} {log : Tape} {s t : Schedule}

def Agrees (s t : Schedule) (n : Nat) := ∀ j, j < n → t.signal j = s.signal j

def idle (_i : Nat) : Signal := .hold .idle

def once (l : Nat) (x : Signal) (i : Nat) : Signal :=
  if i = l then x else .hold .idle

def Stamped (s : Schedule) (i j : Nat) (f : Nat → Signal) : Prop :=
  ∀ k, i ≤ k → k < j → s.signal k = f k

def Segment (decode : History.Decoder) (key : Option Bytes)
    (log : Tape) (i j : Nat) (pc next : Cursor) (shape : Schedule → Prop) : Prop :=
  i ≤ j ∧ ∀ s, Observed decode key s log i → cursor decode key s i = pc →
    ∃ t, Agrees s t i ∧ Observed decode key t log j ∧ cursor decode key t j = next ∧ shape t

end JobChannel.HTTPS.Agent.ServiceElf.Main
