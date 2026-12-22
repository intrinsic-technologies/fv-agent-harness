import Harness.Proofs.LibTablesApplicationSpec

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.LibFoot
open _root_.Harness.Spec.ServiceSlot (Word)
open _root_.Harness.Spec.ServiceSecurity (streamAddr)
open Kernel.Spec.Machine (gpr memLoad)
open X86.Machine
open scoped JobChannel.Startup.Virtual

def GuestStore {σ : Type} [PhysicalMemory σ] (s t : X86.State σ) : Prop :=
  ∃ lo hi : Nat,
    (∀ x : Word, x.toNat < lo ∨ hi ≤ x.toNat →
      PhysicalMemory.read t.external x = PhysicalMemory.read s.external x) ∧
    (((hi = 0 ∨ (0x10002e000 ≤ lo ∧ hi ≤ 0x10002e030)) ∨ 0x10002f280 ≤ lo) ∧
      ArenaStore s.RIP lo hi (memLoad s.external (streamAddr + 0xa8) 64)) ∧
    ∀ u : Slot.CPU, u.RIP = s.RIP → gpr u 0 = gpr s 0 → gpr u 2 = gpr s 2 →
      memLoad u.external (streamAddr + 0x68) 64 = memLoad s.external (streamAddr + 0x68) 64 →
      LibFields.Respects u lo hi

end JobChannel.HTTPS.Agent.ServiceElf.Transport.LibFoot
