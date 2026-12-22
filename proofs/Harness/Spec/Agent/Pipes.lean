import Harness.Spec.Agent.Handoff
import Harness.Spec.Channel.Harness.Ring

variable [deployment : Harness.Spec.Deployment]
set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.Low
def num (i : Nat) := BitVec.ofNat 64 i
end JobChannel.HTTPS.Agent.Low

namespace JobChannel.HTTPS.Agent.Pipes
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout
open _root_.JobChannel.Harness Harness.Spec.Runtime
open Low (Word num)

def index : Pipe → Fin 4
  | .request => 0
  | .reply => 1
  | .command => 2
  | .result => 3

def base (d : Pipe) := ring (index d)
def cell (d : Pipe) (i : Nat) := base d + BitVec.ofNat 64 (24+i)

structure Slot where
  allocated : Bool
  buffer : Ring

def sample (m : Ram) (d : Pipe) : Slot :=
  let p := base d
  ⟨ramReadU32 m p == 1,
   ⟨(ramReadU32 m (p+12)).toNat,(ramReadU32 m (p+16)).toNat,
    fun i => ramReadByte m (cell d i),ramReadU32 m (p+4) != 0,ramReadU32 m (p+8) != 0⟩⟩

structure Journal where
  sent : Bytes
  taken : Bytes
  lost : Option Bytes

def empty : Journal := ⟨[],[],none⟩

def Journal.front (j : Journal) := j.taken.length % chunkMax
def Journal.view (j : Journal) (a : Slot) := {a.buffer with head := j.front}
def Journal.rest (j : Journal) (a : Slot) := j.lost.getD (j.view a).queue.data

def Journal.Valid (j : Journal) (a : Slot) :=
  (j.lost = none → a.allocated = true ∧ a.buffer.used ≤ chunkMax) ∧
    j.taken ++ j.rest a = j.sent

def bytes (r : Ring) (lo n : Nat) : Bytes :=
  List.ofFn fun i : Fin n => r.atIndex (r.index (lo+i.val))

def Same (r t : Ring) (n : Nat) :=
  ∀ i < n, t.atIndex (r.index i) = r.atIndex (r.index i)

def pushed (j : Journal) (a b : Slot) :=
  bytes (j.view b) a.buffer.used (b.buffer.used - a.buffer.used)

def popped (j : Journal) (a b : Slot) :=
  (j.view a).peek (a.buffer.used - b.buffer.used)

def commit (j : Journal) (a b : Slot) : Journal :=
  ⟨j.sent ++ pushed j a b, j.taken ++ popped j a b, none⟩

def retire (j : Journal) (a : Slot) : Journal := {j with lost := some (j.view a).queue.data}

def update (j : Journal) (a b : Slot) :=
  if j.lost = none then
    if b.allocated then commit j a b else retire j a
  else j

def Keeps (j : Journal) (a b : Slot) :=
  Same (j.view a) (j.view b) a.buffer.used

structure Preserves (j : Journal) (a b : Slot) : Prop where
  capacity : j.lost = none → b.allocated = true → b.buffer.used ≤ chunkMax
  cells : j.lost = none → b.allocated = true → Keeps j a b

def increase (j : Journal) (a b : Slot) : Bytes :=
  if j.lost = none ∧ b.allocated = true then pushed j a b else []

def decrease (j : Journal) (a b : Slot) : Bytes :=
  if j.lost = none ∧ b.allocated = true then popped j a b else []

def slot (r : KernelRun) (k n : Nat) (d : Pipe) :=
  sample (r.state (k+n)).cpu.external d

def record (r : KernelRun) (k : Nat) : Nat → Pipe → Journal
  | 0, _ => empty
  | n+1, d => update (record r k n d) (slot r k n d) (slot r k (n+1) d)

def sent (r : KernelRun) (k n : Nat) (d : Pipe) := (record r k n d).sent
def taken (r : KernelRun) (k n : Nat) (d : Pipe) := (record r k n d).taken
def written (r : KernelRun) (k n : Nat) (d : Pipe) :=
  increase (record r k n d) (slot r k n d) (slot r k (n+1) d)
def read (r : KernelRun) (k n : Nat) (d : Pipe) :=
  decrease (record r k n d) (slot r k n d) (slot r k (n+1) d)

structure Frames (r : KernelRun) (k n : Nat) : Prop where
  start : Open (r.state k).cpu.external
  keep : ∀ t < n, ∀ d,
    Preserves (record r k t d) (slot r k t d) (slot r k (t+1) d)

structure Added (before block : Bytes) (i : Nat) (x : UInt8) : Prop where
  lower : before.length ≤ i
  atByte : block[i-before.length]? = some x

def Stays (r : KernelRun) (k : Nat) :=
  ∀ x : Word, x.toNat < 0x220000 →
    (r.state (k+1)).cpu.external[x]? = (r.state k).cpu.external[x]?

def actor (d : Pipe) (wr : Bool) : Fin 16 :=
  match d, wr with
  | .request, false | .reply, true => 0
  | .command, false | .result, true => 1
  | _, _ => 2

def fd (d : Pipe) (wr : Bool) : Fin 32 :=
  match d, wr with
  | .command, true => 3
  | .result, false => 2
  | _, true => 1
  | _, false => 0

def object (d : Pipe) (wr : Bool) : Fin 8 :=
  ⟨2 * (index d).val + wr.toNat,by cases d <;> cases wr <;> decide⟩

def ordinal (d : Pipe) (wr : Bool) : Word := num ((object d wr).val + 1)
def process (d : Pipe) (wr : Bool) := Roles.procAddr (actor d wr)
def descriptorAt (d : Pipe) (wr : Bool) : Word :=
  process d wr + num (776+4*(fd d wr).val)
def openAt (d : Pipe) (wr : Bool) : Word := num (0x211d60+(object d wr).val*24)

end JobChannel.HTTPS.Agent.Pipes
