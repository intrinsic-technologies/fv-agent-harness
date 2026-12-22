import Harness.Proofs.ProcessScrubWalk
import Harness.Proofs.LibTablesGeneric

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs

variable {σ : Type} [PhysicalMemory σ] {s t : X86.State σ} {lo hi : Nat}

theorem ProtectedWrite.still (same : t.external = s.external) : ProtectedWrite s t :=
  ⟨fun _ _ => by rw [same],.still same⟩

variable [Bindings] [translation : Translate_Linear_To_Physical.Semantics σ]
    [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]

theorem ProtectedWrite.outside (ch : Binary.Change s t lo hi)
    (high : 0x100160390 ≤ lo) (away : hi ≤ 0x100de79a4 ∨ 0x103ef1000 ≤ lo) :
    ProtectedWrite s t := by
  refine ⟨Code.preserve ch ?_ ?_,.above ch high⟩
  · change hi ≤ 0x100de79a4 ∨ 0x100de7db0 ≤ lo
    omega
  · change hi ≤ 0x103ef0000 ∨ 0x103ef1000 ≤ lo
    omega

theorem ProtectedWrite.stack (ch : Binary.Change s t lo hi)
    (high : Launch.Machine.srcEnd ≤ lo) : ProtectedWrite s t :=
  .outside ch (Nat.le_trans (by decide : 0x100160390 ≤ Launch.Machine.srcEnd) high)
    (.inr high)

end JobChannel.HTTPS.Agent.ServiceElf.Transport
