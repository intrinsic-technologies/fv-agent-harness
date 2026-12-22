import Harness.Proofs.LibFieldsStoreSpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.LibFoot
open JobChannel.Broker.Linked
open _root_.Harness.Spec.Headline (mbedCode)
open _root_.Harness.Spec.ServiceSlot (Word pcAt)
open _root_.Harness.Spec.ServiceSecurity (slotCpu streamAddr)
open Kernel.Spec.Machine (memLoad)
open X86.Machine (PhysicalMemory)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def ArenaSite (ip : Word) : Prop :=
  ip ∈ [pcAt 0x31,pcAt 0x56,pcAt 0x73,pcAt 0x90,pcAt 0xe7f]

def ArenaStore (ip : Word) (lo hi : Nat) (base : Word) : Prop :=
  (hi ≤ 0x100060130 ∨ 0x100160130 ≤ lo) ∨
    (ArenaSite ip ∧ (ip = pcAt 0xe7f → base.toNat ≤ lo ∧ hi ≤ base.toNat + 0x402d))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.LibFoot
