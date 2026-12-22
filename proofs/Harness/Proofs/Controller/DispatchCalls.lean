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

theorem invoke1f8 [Separate σ] [StackModel σ] (file : dispatchCode.found img)
    (h : FrameAt img s 0x1f8 (n+1) vs) :
    ∃ t, FrameAt img t 0x840 n (pcAt 0x1fd::vs) ∧ Compiled.Pushed s t 0x840 (pcAt 0x1fd) := by
  obtain ⟨t,p⟩ := Compiled.direct (h.site file) h.bank.room 0x840 0x1fd 0x643
    rfl rfl rfl rfl (by decide)
  exact ⟨t,h.afterPush p,p⟩

theorem invoke244 [Separate σ] [StackModel σ] (file : dispatchCode.found img)
    (h : FrameAt img s 0x244 (n+1) vs) :
    ∃ t, FrameAt img t 0x840 n (pcAt 0x249::vs) ∧ Compiled.Pushed s t 0x840 (pcAt 0x249) := by
  obtain ⟨t,p⟩ := Compiled.direct (h.site file) h.bank.room 0x840 0x249 0x5f7
    rfl rfl rfl rfl (by decide)
  exact ⟨t,h.afterPush p,p⟩

theorem invoke2e5 [Separate σ] [StackModel σ] (file : dispatchCode.found img)
    (h : FrameAt img s 0x2e5 (n+1) vs) :
    ∃ t, FrameAt img t 0x840 n (pcAt 0x2ea::vs) ∧ Compiled.Pushed s t 0x840 (pcAt 0x2ea) := by
  obtain ⟨t,p⟩ := Compiled.direct (h.site file) h.bank.room 0x840 0x2ea 0x556
    rfl rfl rfl rfl (by decide)
  exact ⟨t,h.afterPush p,p⟩

theorem invoke355 [Separate σ] [StackModel σ] (file : dispatchCode.found img)
    (h : FrameAt img s 0x355 (n+1) vs) :
    ∃ t, FrameAt img t 0xb00 n (pcAt 0x35a::vs) ∧ Compiled.Pushed s t 0xb00 (pcAt 0x35a) := by
  obtain ⟨t,p⟩ := Compiled.direct (h.site file) h.bank.room 0xb00 0x35a 0x7a6
    rfl rfl rfl rfl (by decide)
  exact ⟨t,h.afterPush p,p⟩

theorem invoke380 [Separate σ] [StackModel σ] (file : dispatchCode.found img)
    (h : FrameAt img s 0x380 (n+1) vs) :
    ∃ t, FrameAt img t 0xb00 n (pcAt 0x385::vs) ∧ Compiled.Pushed s t 0xb00 (pcAt 0x385) := by
  obtain ⟨t,p⟩ := Compiled.direct (h.site file) h.bank.room 0xb00 0x385 0x77b
    rfl rfl rfl rfl (by decide)
  exact ⟨t,h.afterPush p,p⟩

theorem invoke3a2 [Separate σ] [StackModel σ] (file : dispatchCode.found img)
    (h : FrameAt img s 0x3a2 (n+1) vs) :
    ∃ t, FrameAt img t 0xb00 n (pcAt 0x3a7::vs) ∧ Compiled.Pushed s t 0xb00 (pcAt 0x3a7) := by
  obtain ⟨t,p⟩ := Compiled.direct (h.site file) h.bank.room 0xb00 0x3a7 0x759
    rfl rfl rfl rfl (by decide)
  exact ⟨t,h.afterPush p,p⟩

theorem invoke3dd [Separate σ] [StackModel σ] (file : dispatchCode.found img)
    (h : FrameAt img s 0x3dd (n+1) vs) :
    ∃ t, FrameAt img t 0xb00 n (pcAt 0x3e2::vs) ∧ Compiled.Pushed s t 0xb00 (pcAt 0x3e2) := by
  obtain ⟨t,p⟩ := Compiled.direct (h.site file) h.bank.room 0xb00 0x3e2 0x71e
    rfl rfl rfl rfl (by decide)
  exact ⟨t,h.afterPush p,p⟩

theorem invoke417 [Separate σ] [StackModel σ] (file : dispatchCode.found img)
    (h : FrameAt img s 0x417 (n+1) vs) :
    ∃ t, FrameAt img t 0x9f0 n (pcAt 0x41c::vs) ∧ Compiled.Pushed s t 0x9f0 (pcAt 0x41c) := by
  obtain ⟨t,p⟩ := Compiled.direct (h.site file) h.bank.room 0x9f0 0x41c 0x5d4
    rfl rfl rfl rfl (by decide)
  exact ⟨t,h.afterPush p,p⟩

end JobChannel.Controller
