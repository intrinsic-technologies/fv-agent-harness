import Kernel.Spec.Ena

namespace Kernel.Spec.Guarantees
open X86 X86.Machine Kernel.Spec.Layout Kernel.Spec.PacketFilter

namespace Dma

def posted (d : Ena.Device) (pos id : Nat) : Prop :=
  id < 32 ∧ (∃ q, d.rx = some q ∧ pos < q.posted) ∧
  (∃ data, (pos, data) ∈ d.ctrl.rxPool ∧ data.size = 16 ∧
    data[4]? = some id.toUInt8 ∧ data[5]? = some 0) ∧
  ∀ c ∈ d.ctrl.pendingRx.toList ++ d.ctrl.rxBacklog, c.position ≠ pos ∧ c.id ≠ id

def within (w : Ena.DmaWrite) (base size : Nat) : Prop :=
  base ≤ w.addr.toNat ∧ w.addr.toNat < base + size

def receiveWrite (d d' : Ena.Device) (x : Ena.DmaWrite) : Prop :=
  match x.cause with
  | .bufferOnly pos id | .payload pos id =>
    posted d pos id ∧ within x (enaRxBufBase + 2048 * id) 2048
  | .rxCq pos id p =>
    id < 32 ∧ within x (enaRxCqBase + 16 * (p % 256)) 16 ∧
    (∃ q q', d.rx = some q ∧ d'.rx = some q' ∧ q.head ≤ p ∧ p < q'.head ∧ p < q.posted) ∧
    (posted d pos id ∨ ∃ c ∈ d.ctrl.pendingRx.toList ++ d.ctrl.rxBacklog,
      c.position = pos ∧ c.id = id ∧ c.producer = p)
  | _ => True

def adminAddresses (h : Nat) (extended : Bool) : List Nat :=
  let base := enaAcqBase + 64 * (h % 32)
  let offsets := (List.range 60).map (· + 4) ++ [0, 1, 2] ++
    (if extended then [4, 5] else []) ++ [6, 7, 3]
  offsets.map (base + ·)

def otherWrites (ws : List Ena.DmaWrite) : List Ena.DmaWrite :=
  ws.filter fun x => x.cause == .other

def aenqWrites (ws : List Ena.DmaWrite) : List Ena.DmaWrite :=
  ws.filter fun x => match x.cause with | .aenq .. => true | _ => false

def txCompletionWrites (ws : List Ena.DmaWrite) : List Ena.DmaWrite :=
  ws.filter fun x => match x.cause with | .txCq .. => true | _ => false

/-- Offset `+4` is the phase byte. -/
def aenqAddresses (p : Nat) : List Nat :=
  let base := enaAenqBase + 64 * (p % 16)
  ([0, 1, 2, 3] ++ (List.range 59).map (· + 5) ++ [4]).map (base + ·)

/-- Events admitted before disable may still drain in ring 3. `groups = 0` means no new
admission after `SET_FEATURE 26`. -/
def aenqResidual (d d' : Ena.Device) (u : Ena.Input) (ws : List Ena.DmaWrite) : Prop :=
  aenqWrites ws = [] ∨
  ∃ ev rest,
    d.ctrl.disabled = true ∧ d.ctrl.groups = 0 ∧
    d.ctrl.pendingEvents = ev :: rest ∧ ev.size = 64 ∧
    d.ctrl.produced < d.ctrl.credits ∧
    d.ctrl.produced + d.ctrl.pendingEvents.length ≤ d.ctrl.credits ∧
    d.ctrl.credits ≤ d.ctrl.produced + 16 ∧
    u.eventReady = true ∧
    d'.ctrl.pendingEvents = rest ∧
    d'.ctrl.produced = d.ctrl.produced + 1 ∧
    d'.ctrl.credits = d.ctrl.credits ∧
    d'.ctrl.disabled = true ∧ d'.ctrl.groups = 0 ∧
    (aenqWrites ws).map (fun x => x.addr.toNat) = aenqAddresses d.ctrl.produced ∧
    (∀ x ∈ aenqWrites ws, x.cause = .aenq d.ctrl.produced)

def txCompletionAddresses (p : Nat) : List Nat :=
  [0, 1, 2, 4, 5, 6, 7, 3].map (fun i => enaTxCqBase + 8 * (p % 256) + i)

end Dma

end Kernel.Spec.Guarantees
