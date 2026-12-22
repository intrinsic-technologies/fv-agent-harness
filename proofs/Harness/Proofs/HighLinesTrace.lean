import Harness.Proofs.HighLinesSpec

set_option autoImplicit false
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighLines
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open Http Http.Cpu

structure Journal where
  ready : Socket → Slot.CPU → Prop
  keep : ∀ {z s u}, ready z s → SameTransport s u → ready z u
  span : Nat → Nat → List Bytes → Prop
  visit : Nat → Socket → Slot.CPU → Prop
  cut : Nat → Prop
  dest : Word → Prop
  localPC : ∀ i, 0x1bda ≤ i → i < 0x239d → dest (pcAt i)
  refill : dest (pcAt 0x178d)
  join : ∀ {i j l xs ys}, span i j xs → span j l ys →
    ([] ∉ xs ∨ ys = []) → span i l (xs ++ ys)
  extend : ∀ {i j xs}, span i j xs → cut j → cut i

structure Visit (r : KernelRun) (k n t : Nat) (cfg : FilterConfig) (z : Socket)
    (s : Slot.CPU) : Prop where
  online : ∃ peer, Session r k n t cfg z peer s
  eligible : QueueProof.Eligible r k n z s

def cursorOnly (r : KernelRun) (k t : Nat) (cfg : FilterConfig) : Journal where
  ready := QueueProof.Clear
  keep := fun can same => can.preserve same
  span := fun _ _ _ => True
  visit := fun n z s => Visit r k n t cfg z s
  cut := fun _ => WireFromTls r t
  dest := fun _ => True
  localPC := fun _ _ _ => trivial
  refill := trivial
  join := fun _ _ _ => trivial
  extend := fun _ cut => cut

def TakeTrace (A : Journal) : Prop :=
  ∀ {n : Nat} {z : Socket} {s : Slot.CPU} {ra : Word} {xs : Bytes},
    A.visit n z s → A.ready z s →
    Secure.Point s 0x2345 13 [ra] → ra.toNat < memoryLimit Slot.Mem → SafeReturn ra → A.dest ra →
    BlockSpace s → ReadAhead s xs →
    A.cut n ∨ ∃ m y u byte rest bs, n < m ∧ A.visit m y u ∧ ([] ∉ bs → A.ready y u) ∧
      y.prior = z.prior ∧ ByteReturn s u ra xs byte rest ∧
      A.span n m bs ∧ (byte.isSome → [] ∉ bs) ∧
      ∀ more metadata, Http.take ⟨xs,bs ++ more,metadata⟩ =
        byte.map fun x => (x, (⟨rest,more,metadata⟩ : Http.Input))

def GetLineTrace (A : Journal) : Prop :=
  ∀ {n : Nat} {z : Socket} {s : Slot.CPU} {ra : Word} {xs : Bytes} {i : Nat},
    A.visit n z s → A.ready z s →
    Secure.Point s 0x21ee 19 [ra] → ra.toNat < memoryLimit Slot.Mem → SafeReturn ra → A.dest ra →
    LineSpace s → ReadAhead s xs → metaCount s = i → i ≤ 65536 →
    A.cut n ∨ ∃ m y u ans rest count bs, n < m ∧ A.visit m y u ∧ ([] ∉ bs → A.ready y u) ∧
      y.prior = z.prior ∧ LineReturn s u ra xs i ans rest count ∧
      A.span n m bs ∧ (ans.isSome → [] ∉ bs) ∧ Matches getLine xs i bs ans rest count

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighLines
