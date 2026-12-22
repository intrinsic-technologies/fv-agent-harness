import Harness.Proofs.LibTablesGenericSpec
import Harness.Proofs.LibFieldsProtect
import Harness.Proofs.ServiceSecureContract

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.LibFoot
open _root_.Harness.Spec.ServiceSlot (Word)
open _root_.Harness.Spec.ServiceSecurity (streamAddr)
open JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {lo hi : Nat}

section
variable {σ : Type} [PhysicalMemory σ] {s t : X86.State σ}

theorem GuestStore.reads
    (same : ∀ x : Word, x.toNat < lo ∨ hi ≤ x.toNat →
      PhysicalMemory.read t.external x = PhysicalMemory.read s.external x)
    (safe : (hi = 0 ∨ (0x10002e000 ≤ lo ∧ hi ≤ 0x10002e030)) ∨
      (0x10002f280 ≤ lo ∧ hi ≤ 0x100060130) ∨ 0x100160390 ≤ lo) : GuestStore s t :=
  ⟨lo,hi,same,⟨by omega,.inl (by omega)⟩,fun _ _ _ _ _ => LibFields.Respects.outside (by omega)⟩

theorem GuestStore.still (same : t.external = s.external) : GuestStore s t :=
  .reads (lo := 0) (hi := 0) (fun x _ => by rw [same]) (.inl (.inl rfl))

variable [Bindings] [translation : Translate_Linear_To_Physical.Semantics σ]
    [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]

theorem GuestStore.outside (d : Binary.Change s t lo hi)
    (safe : (hi = 0 ∨ (0x10002e000 ≤ lo ∧ hi ≤ 0x10002e030)) ∨
      (0x10002f280 ≤ lo ∧ hi ≤ 0x100060130) ∨ 0x100160390 ≤ lo) : GuestStore s t :=
  .reads d.other safe

theorem GuestStore.above (d : Binary.Change s t lo hi) (safe : 0x100160390 ≤ lo) :
    GuestStore s t :=
  .outside d (.inr (.inr safe))

theorem GuestStore.stack (d : Binary.Change s t lo hi) (room : Secure.globalEnd ≤ lo) :
    GuestStore s t :=
  .above d (Nat.le_trans (by decide : 0x100160390 ≤ Secure.globalEnd) room)

end

open Kernel.Spec.Machine (gpr)

variable {s t u : Slot.CPU}

end JobChannel.HTTPS.Agent.ServiceElf.Transport.LibFoot
