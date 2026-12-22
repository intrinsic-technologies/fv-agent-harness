import Harness.Spec.Agent.Pipes
import Harness.Spec.Agent.Device

variable [deployment : Harness.Spec.Deployment]
set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.Low
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout
open Harness.Spec.Runtime Device

structure NoIssue (r : KernelRun) (k : Nat) : Prop where
  driven : ∀ {σ : Type} {m : Monitor σ} {action : Device.Action σ}, Synced m r k →
    action.input = environment r.env m.bus.index → action.writes = [] →
    action.count = 0 → Driven action m.bus r k

def remoteByte (x : Word) := 0x1a00000 ≤ x.toNat ∧ x.toNat < 0x21a00000 ∨ 2^32 ≤ x.toNat

def High (m m' : Ram) := ∀ x : Word, remoteByte x → m[x]? = m'[x]?

namespace Direct
def Protected (x : Word) := x.toNat < 0x1600000 ∨ remoteByte x
end Direct

namespace Sched
abbrev M (r : KernelRun) (k : Nat) := (r.state k).cpu.external
end Sched

end JobChannel.HTTPS.Agent.Low

namespace JobChannel.HTTPS.Agent.Pipes
open _root_.JobChannel.Harness Harness.Spec.Runtime

inductive Transfer where
  | idle
  | send (d : Pipe) (data : Bytes)
  | take (d : Pipe) (data : Bytes)

def Transfer.out : Transfer → Pipe → Bytes
  | .send d data, e => if d = e then data else []
  | _,_ => []

def Transfer.incoming : Transfer → Pipe → Bytes
  | .take d data, e => if d = e then data else []
  | _,_ => []

def Transfer.core (x : Transfer) (d : Pipe) :=
  if d.writes then x.out d else x.incoming d

def Changes (r : KernelRun) (k n : Nat) (evt : Transfer) :=
  ∀ d, written r k n d = evt.out d ∧ read r k n d = evt.incoming d

structure Entry where
  event : Transfer
  passive : Bool

abbrev Tape := Nat → Entry

structure Checked (r : KernelRun) (k : Nat) (log : Tape) (n : Nat) : Prop where
  frames : Frames r k n
  effect : ∀ i < n, Changes r k i (log i).event
  privateSteps : ∀ i < n, (log i).passive = true → Low.NoIssue r (k+i)

def issued (tape : Tape) : Nat → Pipe → Bytes
  | 0, _ => []
  | n+1, d => issued tape n d ++ (tape n).event.out d

def acquired (tape : Tape) : Nat → Pipe → Bytes
  | 0, _ => []
  | n+1, d => acquired tape n d ++ (tape n).event.incoming d

def coreBytes (tape : Tape) (i t : Nat) (d : Pipe) :=
  (List.range' i (t-i)).flatMap fun j => (tape j).event.core d

end JobChannel.HTTPS.Agent.Pipes

namespace JobChannel.HTTPS.Agent.Device
open Kernel.Spec Kernel.Spec.Platform Harness.Spec.Runtime Disclosure

def passive (k n : Nat) (log : Pipes.Tape) (i : Nat) :=
  k ≤ i ∧ i < k+n ∧ (log (i-k)).passive = true

inductive Script {σ : Type} (d : Driver σ) (r : KernelRun) (skip : Nat → Prop) :
    Nat → Monitor σ → List Pulse → Prop
  | nil {i : Nat} {m : Monitor σ} : Script d r skip i m []
  | privateStep {i : Nat} {m : Monitor σ} {x : Pulse} {xs : List Pulse}
      (matched : skip i)
      (world : (d.act m.state m.bus x).input = environment r.env m.bus.index)
      (noWrites : (d.act m.state m.bus x).writes = [])
      (silent : (d.act m.state m.bus x).count = 0)
      (more : Script d r skip (i+1) (d.step m x).1 xs) :
      Script d r skip i m (x::xs)
  | device {i : Nat} {m : Monitor σ} {x : Pulse} {xs : List Pulse}
      (step : Driven (d.act m.state m.bus x) m.bus r i)
      (more : Script d r skip (i+1) (d.step m x).1 xs) :
      Script d r skip i m (x::xs)

structure Inputs {σ : Type} (d : Driver σ) (r : KernelRun) (k n : Nat)
    (log : Pipes.Tape) (ps : List Pulse) : Prop where
  mac : d.mac = r.world.deviceMac
  initial : d.initial = Boot.reset r.world
  profile : d.report.Selected r ps.length
  steps : Script d r (passive k n log) 0 d.init ps
  covered : r.Covered ps.length

end JobChannel.HTTPS.Agent.Device
