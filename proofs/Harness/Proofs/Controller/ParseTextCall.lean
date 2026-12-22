import Harness.Proofs.Controller.ParseCode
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

theorem invoke5cb [Separate σ] [StackModel σ] (file : parseCode.found img)
    (h : FrameAt img s 0x5cb (n+1) vs) :
    ∃ t, FrameAt img t 0x9f0 n (pcAt 0x5d0::vs) ∧ Compiled.Pushed s t 0x9f0 (pcAt 0x5d0) := by
  obtain ⟨t,p⟩ := Compiled.direct (h.site file) h.bank.room 0x9f0 0x5d0 0x420
    rfl rfl rfl rfl (by decide)
  exact ⟨t,h.afterPush p,p⟩

end JobChannel.Controller
