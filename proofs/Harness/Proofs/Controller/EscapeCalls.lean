import Harness.Proofs.Controller.DriveCode
import Harness.Proofs.Controller.Frame

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Controller
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ]
variable {ed : Edition}

theorem invokec06 [Separate σ] [StackModel σ] (file : (escapeCode ed).found img)
    (h : FrameAt img s 0xc06 (n+1) vs) :
    ∃ t, FrameAt img t 0x460 n (pcAt 0xc0b::vs) ∧ Compiled.Pushed s t 0x460 (pcAt 0xc0b) := by
  obtain ⟨t,p⟩ := Compiled.direct (h.site file) h.bank.room 0x460 0xc0b 0xfffff855
    rfl rfl rfl rfl (by decide)
  exact ⟨t,h.afterPush p,p⟩

theorem invokec17 [Separate σ] [StackModel σ] (file : (escapeCode ed).found img)
    (h : FrameAt img s 0xc17 (n+1) vs) :
    ∃ t, FrameAt img t 0x460 n (pcAt 0xc1c::vs) ∧ Compiled.Pushed s t 0x460 (pcAt 0xc1c) := by
  obtain ⟨t,p⟩ := Compiled.direct (h.site file) h.bank.room 0x460 0xc1c 0xfffff844
    rfl rfl rfl rfl (by decide)
  exact ⟨t,h.afterPush p,p⟩

end JobChannel.Controller
