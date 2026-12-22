import Harness.Proofs.ProcessTransportRecvPhysical

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvBlock.Routine
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Http.Cpu Secure Bio
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

abbrev InBody (pc : Word) : Prop :=
  (pcAt 0x1685).toNat ≤ pc.toNat ∧ pc.toNat < (pcAt 0x16fd).toNat

abbrev DirectWrite (root s u : Slot.CPU) : Prop :=
  Binary.Change s u ((stackPtr root).toNat - 32) (stackPtr root).toNat

inductive Edges (root : Slot.CPU) : Slot.CPU → Slot.CPU → Prop
  | nil (s : Slot.CPU) : Edges root s s
  | cons {s u v : Slot.CPU} : InBody s.RIP → CertStep s u →
      DirectWrite root s u →
      Edges root u v → Edges root s v

def ToClock : Prop :=
  ∀ {root : Slot.CPU} {ra : Word}, Launch.Machine.Frame root 0x1685 45 [ra] →
    ∃ s u, SavedArgs root s 0x1692 42 ra ∧
      Binary.Change root s ((stackPtr root).toNat - 24) (stackPtr root).toNat ∧
      Edges root root s ∧ Pushed s u 0x164 (pcAt 0x1697) ∧ CertStep s u ∧
      DirectWrite root s u

def FromClock : Prop :=
  ∀ {root s : Slot.CPU} {ra : Word}, SavedArgs root s 0x1697 42 ra →
    GlobalAccess s → ra.toNat < memoryLimit Slot.Mem → SafeReturn ra →
    ∃ u, Edges root s u ∧
      Binary.Change s u ((stackPtr root).toNat - 32) (stackPtr root).toNat ∧
      (Back root s u ra ∨ ∃ a, ReceiveCall root a u 41 ra)

def FromReceive : Prop :=
  ∀ {root s u t : Slot.CPU} {ra : Word}, ReceiveCall root s u 41 ra →
    ra.toNat < memoryLimit Slot.Mem → SafeReturn ra →
    Launch.Machine.Frame t 0x16e4 0 (saved root ra) →
    stackPtr t = stackPtr u + 8 → Kept u t →
    ∃ v, Edges root t v ∧ Back root t v ra

end JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvBlock.Routine
