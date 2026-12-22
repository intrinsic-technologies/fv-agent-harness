import Harness.Proofs.ServiceWallTimeBody
import Harness.Proofs.HighMainCertPath
import Harness.Proofs.LibTablesGeneric

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.WallTime
open _root_.Harness.Spec.Headline (mbedCode)
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs

abbrev ReturnTarget (ra : Word) : Prop :=
  ra ≠ pcAt 0x49b8 ∧ ra ≠ pcAt 0x1a82 ∧ ra ≠ pcAt 0x18cc

theorem caller {ra : Word} (ok : mbedCode ra ∨ ra = pcAt 0x1362) : ReturnTarget ra := by
  rcases ok with lib | rfl
  · refine ⟨?_,?_,?_⟩ <;> intro eq <;> rw [eq] at lib <;>
      revert lib <;> unfold mbedCode <;> decide
  · decide

variable {σ : Type} [PhysicalMemory σ] {s t : X86.State σ}

theorem target {ra : Word} (ip : t.RIP = ra) (ok : ReturnTarget ra := by decide) :
    ProtectedTarget t := by
  unfold ProtectedTarget
  rw [ip]
  exact ⟨ok.1,ok.2.1,fun eq => (ok.2.2 eq).elim⟩

theorem unchanged (mem : t.external = s.external) : ProtectedWrite s t :=
  ⟨fun _ _ => by rw [mem],LibFoot.GuestStore.still mem⟩

variable [Bindings] [Translate_Linear_To_Physical.Semantics σ]
  [Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ] {lo hi : Nat}

theorem stack (ch : Binary.Change s t lo hi) (high : Secure.globalEnd ≤ lo) :
    ProtectedWrite s t :=
  ⟨Code.preserve ch (.inr (Nat.le_trans (by decide) high)) (.inr high),
    LibFoot.GuestStore.stack ch high⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.WallTime
