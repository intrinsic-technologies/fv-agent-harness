import Harness.Proofs.Controller.ParseDigits
import Harness.Proofs.Controller.ParseExtraSites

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

namespace Parsing
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {cnt size calls idx seen off : Nat}
  {ch tag : UInt8} {name body rest : Bytes} {keys olds : List Bytes}
  {item : Harness.Item} {batch todo : List Harness.Item} {call : Harness.Call}

theorem punctuation (h : Site parseCode s 0x777)
    (v : gpr s 2 = ch.toBitVec.setWidth 64) (choice : ch = 95 ∨ ch = 45) :
    ∃ t, Compiled.Cursor parseCode s t 0x730 ∧ TestStep s t := by
  obtain ⟨a,pa,ea,fa⟩ := at777 (Compiled.start h)
  obtain ⟨b,pb,eb⟩ := at77a pa
  rw [fa,octet,v,octet_wide] at pb
  have start := ((TestStep.refl s).same ea).same eb
  rcases choice with rfl|rfl
  · exact ⟨b,pb,start⟩
  · obtain ⟨c,pc,ec⟩ := at77c pb
    obtain ⟨d,pd,ed,fd⟩ := at780 pc
    obtain ⟨t,pt,et⟩ := at784 pd
    rw [fd,dword,ec,octet,eb,ea,v] at pt
    exact ⟨t,pt,((start.write ec).same ed).same et⟩

theorem acceptChar (h : Site parseCode s 0x75c)
    (v : gpr s 2 = ch.toBitVec.setWidth 64) (ok : Harness.idChar ch = true) :
    ∃ t, Compiled.Cursor parseCode s t 0x730 ∧ TestStep s t := by
  have valid := allowed ch ok
  obtain ⟨a,pa,ka⟩ := digits h v
  by_cases first : digit ch = true
  · rw [ite_eq_left first] at pa; exact ⟨a,pa,ka⟩
  rw [ite_eq_right first] at pa
  obtain ⟨b,pb,kb⟩ := letters pa.toSite ((ka 2 (by decide)).trans v)
  have keep := ka.then kb
  by_cases second : letter ch = true
  · rw [ite_eq_left second] at pb; exact ⟨b,pa.join pb,keep⟩
  rw [ite_eq_right second] at pb
  obtain ⟨t,pt,kt⟩ := punctuation pb.toSite ((keep 2 (by decide)).trans v)
    ((valid.resolve_left first).resolve_left second)
  exact ⟨t,(pa.join pb).join pt,keep.then kt⟩

theorem readChar (h : Site parseCode s 0x756) (src : ByteSource s (gpr s 9) d)
    (cursor : gpr s 13 = word (i+1)) (lt : i < d.length) (ok : Harness.idChar d[i] = true) :
    ∃ t, Compiled.Cursor parseCode s t 0x730 ∧ Quiet s t ∧
      octet t 2 = d[i].toBitVec ∧ gpr t 13 = word (i+1) ∧ gpr t 11 = gpr s 11 ∧
      gpr t 10 = gpr s 10 := by
  obtain ⟨a,pa,ea⟩ := at756 (Compiled.start h) (by rw [cursor,sourceIndex]; exact src.read i lt)
  rw [cursor,sourceIndex,resident8 src.data i lt] at ea
  have val : gpr a 2 = d[i].toBitVec.setWidth 64 := by rw [ea]; rfl
  obtain ⟨t,pt,kt⟩ := acceptChar pa.toSite val ok
  refine ⟨t,pa.join pt,((Quiet.refl s).write ea).then kt.quiet,?_,?_,?_,?_⟩
  · rw [octet,kt 2 (by decide),val,octet_wide]
  · rw [kt 13 (by decide),ea]; exact cursor
  · rw [kt 11 (by decide),ea]; rfl
  · rw [kt 10 (by decide),ea]; rfl

end Parsing

end JobChannel.Controller
