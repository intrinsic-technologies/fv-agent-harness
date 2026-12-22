import Harness.Proofs.ServiceStepsJournal
import Harness.Proofs.ServiceStepsPipe
import Harness.Proofs.ServiceHttpResult

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace JobChannel.HTTPS.Agent.ServiceElf.Code
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate
open JobChannel.CoreTransfer hiding Path
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open ServiceElf.Http.Cpu
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ} {i j : Nat}
open Launch.Machine (srcEnd srcAddr dstEnd dstAddr textEnd)
open _root_.JobChannel.Harness
variable [DataModel σ] {root a b : X86.State σ} {key : Option Bytes}
  {loop : Main.Loop} {book : History.State} {bs xs : Bytes} {env : Secure.Environment σ}
  {n d len : Nat}
open Secure (Environment Mixed externalBytes)
open Main (Segment)
variable {disc : Secure.Disclosure σ} {decode : History.Decoder} {wire raw q : Bytes}
  {pc next last : Main.Cursor} {es fs : List (Secure.Event σ)} {p : Port}
  {v : Clock.Reading} {log : Pipes.Tape}

variable {sched other : Main.Schedule} {l : Nat} {sig : Main.Signal}

def FinalBoundary (env : Environment σ) (log : Pipes.Tape) (i j : Nat)
    (es : List (Secure.Event σ)) (l : Nat) : Prop :=
  ∃ pre e, es = pre ++ [e] ∧ Slot.Timeline env log i l pre ∧
    Slot.Binding env log l e ∧ Slot.Quiet log (l+1) j

inductive Projection (env : Environment σ) (disc : Secure.Disclosure σ)
    (decode : History.Decoder) (key : Option Bytes) (log : Pipes.Tape) :
    Nat → Nat → List (Secure.Event σ) → Main.Schedule → Prop
  | empty {i j : Nat} {sched : Main.Schedule} (lo : i ≤ j) (quiet : Slot.Quiet log i j)
      (idle : Main.Stamped sched i j Main.idle) : Projection env disc decode key log i j [] sched
  | clock {i j : Nat} {a b : X86.State σ} {v : Clock.Reading} {sched : Main.Schedule}
      (site : At a 0x279) (response : Clock.Response a b v)
      (stamp : AtTick env log i j a b (.clock v.ns.toNat) sched) :
      Projection env disc decode key log i j [.syscall a b] sched
  | pipe {i j : Nat} {a b : X86.State σ} {p : Port} {bs : Bytes} {sched : Main.Schedule}
      (site : At a p.site) (number : gpr a 0 = p.fd) (args : gpr a 7 = p.fd)
      (transfer : Port.Trap env a b bs)
      (stamp : AtTick env log i j a b (Port.marker p b bs) sched) :
      Projection env disc decode key log i j [.syscall a b] sched
  | post {i l j : Nat} {a b : X86.State σ} {es : List (Secure.Event σ)}
      {loop : Main.Loop} {q wire raw : Bytes} {o : Http.Outcomes} {sched : Main.Schedule}
      (low : i ≤ l) (high : l < j) (last : FinalBoundary env log i j es l)
      (enabled : key.isSome = true)
      (args : PostReady a (pcAt 0x4aed) (key.getD []) wire)
      (result : PostResult env disc a b (pcAt 0x4aed) (key.getD []) wire raw)
      (trace : PostWitness env disc a b (key.getD []) wire raw es o)
      (cold : Secure.ZeroArena a.external)
      (selected : Main.cursor decode key sched l = .post loop q wire)
      (stamp : Main.Stamped sched i j (Main.once l (.exchange o))) :
      Projection env disc decode key log i j es sched
  | join {i j k : Nat} {es fs : List (Secure.Event σ)} {sched : Main.Schedule}
      (one : Projection env disc decode key log i j es sched)
      (two : Projection env disc decode key log j k fs sched) :
      Projection env disc decode key log i k (es ++ fs) sched

end JobChannel.HTTPS.Agent.ServiceElf.Code
