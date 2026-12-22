import Harness.Proofs.Controller.DriveChecked
import Harness.Proofs.Controller.RecordCalls
import Harness.Proofs.Controller.RecordMessageSites
import Harness.Proofs.Controller.RecordIdSites
import Harness.Proofs.Controller.RecordNameSites
import Harness.Proofs.Controller.RecordArgsSites
import Harness.Proofs.Controller.RecordOutputSites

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

theorem check874 : Check σ (recordCode ed) 0x874 0x87c 0x9da := by
  intro s h
  obtain ⟨a,pa,ea,fa⟩ := at874 (Compiled.start h)
  obtain ⟨t,pt,et⟩ := at876 pa
  rw [fa] at pt
  exact ⟨t,pt,et.trans ea⟩

theorem check888 : Check σ (recordCode ed) 0x888 0x890 0x9da := by
  intro s h
  obtain ⟨a,pa,ea,fa⟩ := at888 (Compiled.start h)
  obtain ⟨t,pt,et⟩ := at88a pa
  rw [fa] at pt
  exact ⟨t,pt,et.trans ea⟩

theorem check8ca : Check σ (recordCode ed) 0x8ca 0x8d2 0x9da := by
  intro s h
  obtain ⟨a,pa,ea,fa⟩ := at8ca (Compiled.start h)
  obtain ⟨t,pt,et⟩ := at8cc pa
  rw [fa] at pt
  exact ⟨t,pt,et.trans ea⟩

theorem check8fc : Check σ (recordCode ed) 0x8fc 0x904 0x9da := by
  intro s h
  obtain ⟨a,pa,ea,fa⟩ := at8fc (Compiled.start h)
  obtain ⟨t,pt,et⟩ := at8fe pa
  rw [fa] at pt
  exact ⟨t,pt,et.trans ea⟩

theorem check915 : Check σ (recordCode ed) 0x915 0x91d 0x9da := by
  intro s h
  obtain ⟨a,pa,ea,fa⟩ := at915 (Compiled.start h)
  obtain ⟨t,pt,et⟩ := at917 pa
  rw [fa] at pt
  exact ⟨t,pt,et.trans ea⟩

theorem check939 : Check σ (recordCode ed) 0x939 0x941 0x9da := by
  intro s h
  obtain ⟨a,pa,ea,fa⟩ := at939 (Compiled.start h)
  obtain ⟨t,pt,et⟩ := at93b pa
  rw [fa] at pt
  exact ⟨t,pt,et.trans ea⟩

theorem check952 : Check σ (recordCode ed) 0x952 0x95a 0x9da := by
  intro s h
  obtain ⟨a,pa,ea,fa⟩ := at952 (Compiled.start h)
  obtain ⟨t,pt,et⟩ := at954 pa
  rw [fa] at pt
  exact ⟨t,pt,et.trans ea⟩

theorem check966 : Check σ (recordCode ed) 0x966 0x96a 0x9da := by
  intro s h
  obtain ⟨a,pa,ea,fa⟩ := at966 (Compiled.start h)
  obtain ⟨t,pt,et⟩ := at968 pa
  rw [fa] at pt
  exact ⟨t,pt,et.trans ea⟩

theorem check97b : Check σ (recordCode ed) 0x97b 0x97f 0x9da := by
  intro s h
  obtain ⟨a,pa,ea,fa⟩ := at97b (Compiled.start h)
  obtain ⟨t,pt,et⟩ := at97d pa
  rw [fa] at pt
  exact ⟨t,pt,et.trans ea⟩

theorem check98a : Check σ (recordCode ed) 0x98a 0x98e 0x9da := by
  intro s h
  obtain ⟨a,pa,ea,fa⟩ := at98a (Compiled.start h)
  obtain ⟨t,pt,et⟩ := at98c pa
  rw [fa] at pt
  exact ⟨t,pt,et.trans ea⟩

theorem check99f : Check σ (recordCode ed) 0x99f 0x9a3 0x9da := by
  intro s h
  obtain ⟨a,pa,ea,fa⟩ := at99f (Compiled.start h)
  obtain ⟨t,pt,et⟩ := at9a1 pa
  rw [fa] at pt
  exact ⟨t,pt,et.trans ea⟩

theorem check9c5 : Check σ (recordCode ed) 0x9c5 0x9c9 0x9da := by
  intro s h
  obtain ⟨a,pa,ea,fa⟩ := at9c5 (Compiled.start h)
  obtain ⟨t,pt,et⟩ := at9c7 pa
  rw [fa] at pt
  exact ⟨t,pt,et.trans ea⟩

end Writing

end JobChannel.Controller
