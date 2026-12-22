import Harness.Proofs.PipeByteOrigins
import Harness.Proofs.Direct.Controller

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent.Core
open Kernel.Spec Kernel.Spec.Layout Harness.Spec.Runtime
open _root_.JobChannel.Harness Controller Controller.Dispatch
open Pipes (sent taken written read Frames)
open X86.Machine JobChannel.Startup

def output (p : Ports) : Pipe → Bytes
  | .request => produced p.request
  | .reply => p.reply.received
  | .command => produced p.command
  | .result => p.result.received

def stream (r : KernelRun) (k n : Nat) (d : Pipe) :=
  if d.writes then sent r k n d else taken r k n d

def delta (r : KernelRun) (k n : Nat) (d : Pipe) :=
  if d.writes then written r k n d else read r k n d

def interval (r : KernelRun) (k i j : Nat) (d : Pipe) :=
  (List.range' i (j-i)).flatMap fun t => delta r k t d

def Matches (r : KernelRun) (k i j : Nat) (p q : Ports) :=
  i ≤ j ∧ ∀ d, output q d = output p d ++ interval r k i j d

def Same (r : KernelRun) (k i : Nat) (p : Ports) :=
  ∀ d, output p d = stream r k i d

variable {r : KernelRun} {k n i j : Nat} {p q : Ports}

theorem stream_next (r : KernelRun) (k n : Nat) (d : Pipe) :
    stream r k (n+1) d = stream r k n d ++ delta r k n d := by
  unfold stream delta
  split
  · exact Pipes.sent_next ..
  · exact Pipes.taken_next ..

theorem split (le : i ≤ j) (r : KernelRun) (k : Nat) (d : Pipe) :
    stream r k j d = stream r k i d ++ interval r k i j d := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction n with
  | zero => simp [interval]
  | succ n ih =>
    rw [Nat.add_succ,stream_next,ih,List.append_assoc]
    have step : List.range' i (i+n+1-i) = List.range' i (i+n-i) ++ [i+n] := by
      rw [show i+n+1-i = n+1 by omega,show i+n-i = n by omega]
      exact (List.range'_append_1 (s := i) (m := n) (n := 1)).symm
    simp only [interval,step,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]

theorem Matches.advance (h : Matches r k i j p q) (prev : Same r k i p) : Same r k j q := by
  intro d
  rw [h.2 d,prev,split h.1]

theorem initial (r : KernelRun) (k n : Nat) (signals : List CoreTransfer.Signal) :
    Same r k 0 (Ports.initial (sent r k n .reply) (sent r k n .result) signals) := by
  intro d
  cases d <;> rfl

end JobChannel.HTTPS.Agent.Core
