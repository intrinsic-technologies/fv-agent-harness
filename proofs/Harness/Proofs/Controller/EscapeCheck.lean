import Harness.Proofs.Controller.DriveChecked
import Harness.Proofs.Controller.EscapePlainSites
import Harness.Proofs.Controller.EscapeCalls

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

namespace Writing
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v sp fp : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {ed : Edition} {level off len count tag slot yes no : Nat}
  {tail body token pre left right : Bytes} {mode : Bool} {ch : UInt8}
  {item : Harness.Item} {items : List Harness.Item} {call : Harness.Call}
  {keys : List Bytes} {cfg : Harness.Config}

theorem checkc0b : Check σ (escapeCode ed) 0xc0b 0xc0f 0xc3e := by
  intro s h
  obtain ⟨a,pa,ea,fa⟩ := atc0b (Compiled.start h)
  obtain ⟨t,pt,et⟩ := atc0d pa
  rw [fa] at pt
  exact ⟨t,pt,et.trans ea⟩

theorem checkc1c : Check σ (escapeCode ed) 0xc1c 0xc20 0xc3e := by
  intro s h
  obtain ⟨a,pa,ea,fa⟩ := atc1c (Compiled.start h)
  obtain ⟨t,pt,et⟩ := atc1e pa
  rw [fa] at pt
  exact ⟨t,pt,et.trans ea⟩

end Writing

end JobChannel.Controller
