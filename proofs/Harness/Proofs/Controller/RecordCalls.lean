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

theorem invoke86f [Separate σ] [StackModel σ] (file : (recordCode ed).found img)
    (h : FrameAt img s 0x86f (n+1) vs) :
    ∃ t, FrameAt img t 0x460 n (pcAt 0x874::vs) ∧ Compiled.Pushed s t 0x460 (pcAt 0x874) := by
  obtain ⟨t,p⟩ := Compiled.direct (h.site file) h.bank.room 0x460 0x874 0xfffffbec
    rfl rfl rfl rfl (by decide)
  exact ⟨t,h.afterPush p,p⟩

theorem invoke883 [Separate σ] [StackModel σ] (file : (recordCode ed).found img)
    (h : FrameAt img s 0x883 (n+1) vs) :
    ∃ t, FrameAt img t 0xb80 n (pcAt 0x888::vs) ∧ Compiled.Pushed s t 0xb80 (pcAt 0x888) := by
  obtain ⟨t,p⟩ := Compiled.direct (h.site file) h.bank.room 0xb80 0x888 0x2f8
    rfl rfl rfl rfl (by decide)
  exact ⟨t,h.afterPush p,p⟩

theorem invoke8c5 [Separate σ] [StackModel σ] (file : (recordCode ed).found img)
    (h : FrameAt img s 0x8c5 (n+1) vs) :
    ∃ t, FrameAt img t 0x460 n (pcAt 0x8ca::vs) ∧ Compiled.Pushed s t 0x460 (pcAt 0x8ca) := by
  obtain ⟨t,p⟩ := Compiled.direct (h.site file) h.bank.room 0x460 0x8ca 0xfffffb96
    rfl rfl rfl rfl (by decide)
  exact ⟨t,h.afterPush p,p⟩

theorem invoke8f7 [Separate σ] [StackModel σ] (file : (recordCode ed).found img)
    (h : FrameAt img s 0x8f7 (n+1) vs) :
    ∃ t, FrameAt img t 0x460 n (pcAt 0x8fc::vs) ∧ Compiled.Pushed s t 0x460 (pcAt 0x8fc) := by
  obtain ⟨t,p⟩ := Compiled.direct (h.site file) h.bank.room 0x460 0x8fc 0xfffffb64
    rfl rfl rfl rfl (by decide)
  exact ⟨t,h.afterPush p,p⟩

theorem invoke910 [Separate σ] [StackModel σ] (file : (recordCode ed).found img)
    (h : FrameAt img s 0x910 (n+1) vs) :
    ∃ t, FrameAt img t 0x460 n (pcAt 0x915::vs) ∧ Compiled.Pushed s t 0x460 (pcAt 0x915) := by
  obtain ⟨t,p⟩ := Compiled.direct (h.site file) h.bank.room 0x460 0x915 0xfffffb4b
    rfl rfl rfl rfl (by decide)
  exact ⟨t,h.afterPush p,p⟩

theorem invoke934 [Separate σ] [StackModel σ] (file : (recordCode ed).found img)
    (h : FrameAt img s 0x934 (n+1) vs) :
    ∃ t, FrameAt img t 0x460 n (pcAt 0x939::vs) ∧ Compiled.Pushed s t 0x460 (pcAt 0x939) := by
  obtain ⟨t,p⟩ := Compiled.direct (h.site file) h.bank.room 0x460 0x939 0xfffffb27
    rfl rfl rfl rfl (by decide)
  exact ⟨t,h.afterPush p,p⟩

theorem invoke94d [Separate σ] [StackModel σ] (file : (recordCode ed).found img)
    (h : FrameAt img s 0x94d (n+1) vs) :
    ∃ t, FrameAt img t 0x460 n (pcAt 0x952::vs) ∧ Compiled.Pushed s t 0x460 (pcAt 0x952) := by
  obtain ⟨t,p⟩ := Compiled.direct (h.site file) h.bank.room 0x460 0x952 0xfffffb0e
    rfl rfl rfl rfl (by decide)
  exact ⟨t,h.afterPush p,p⟩

theorem invoke961 [Separate σ] [StackModel σ] (file : (recordCode ed).found img)
    (h : FrameAt img s 0x961 (n+1) vs) :
    ∃ t, FrameAt img t 0xb80 n (pcAt 0x966::vs) ∧ Compiled.Pushed s t 0xb80 (pcAt 0x966) := by
  obtain ⟨t,p⟩ := Compiled.direct (h.site file) h.bank.room 0xb80 0x966 0x21a
    rfl rfl rfl rfl (by decide)
  exact ⟨t,h.afterPush p,p⟩

theorem invoke976 [Separate σ] [StackModel σ] (file : (recordCode ed).found img)
    (h : FrameAt img s 0x976 (n+1) vs) :
    ∃ t, FrameAt img t 0x460 n (pcAt 0x97b::vs) ∧ Compiled.Pushed s t 0x460 (pcAt 0x97b) := by
  obtain ⟨t,p⟩ := Compiled.direct (h.site file) h.bank.room 0x460 0x97b 0xfffffae5
    rfl rfl rfl rfl (by decide)
  exact ⟨t,h.afterPush p,p⟩

theorem invoke985 [Separate σ] [StackModel σ] (file : (recordCode ed).found img)
    (h : FrameAt img s 0x985 (n+1) vs) :
    ∃ t, FrameAt img t 0x460 n (pcAt 0x98a::vs) ∧ Compiled.Pushed s t 0x460 (pcAt 0x98a) := by
  obtain ⟨t,p⟩ := Compiled.direct (h.site file) h.bank.room 0x460 0x98a 0xfffffad6
    rfl rfl rfl rfl (by decide)
  exact ⟨t,h.afterPush p,p⟩

theorem invoke99a [Separate σ] [StackModel σ] (file : (recordCode ed).found img)
    (h : FrameAt img s 0x99a (n+1) vs) :
    ∃ t, FrameAt img t 0x460 n (pcAt 0x99f::vs) ∧ Compiled.Pushed s t 0x460 (pcAt 0x99f) := by
  obtain ⟨t,p⟩ := Compiled.direct (h.site file) h.bank.room 0x460 0x99f 0xfffffac1
    rfl rfl rfl rfl (by decide)
  exact ⟨t,h.afterPush p,p⟩

theorem invoke9af [Separate σ] [StackModel σ] (file : (recordCode ed).found img)
    (h : FrameAt img s 0x9af (n+1) vs) :
    ∃ t, FrameAt img t 0x460 n (pcAt 0x9b4::vs) ∧ Compiled.Pushed s t 0x460 (pcAt 0x9b4) := by
  obtain ⟨t,p⟩ := Compiled.direct (h.site file) h.bank.room 0x460 0x9b4 0xfffffaac
    rfl rfl rfl rfl (by decide)
  exact ⟨t,h.afterPush p,p⟩

theorem invoke9c0 [Separate σ] [StackModel σ] (file : (recordCode ed).found img)
    (h : FrameAt img s 0x9c0 (n+1) vs) :
    ∃ t, FrameAt img t 0xb80 n (pcAt 0x9c5::vs) ∧ Compiled.Pushed s t 0xb80 (pcAt 0x9c5) := by
  obtain ⟨t,p⟩ := Compiled.direct (h.site file) h.bank.room 0xb80 0x9c5 0x1bb
    rfl rfl rfl rfl (by decide)
  exact ⟨t,h.afterPush p,p⟩

end JobChannel.Controller
