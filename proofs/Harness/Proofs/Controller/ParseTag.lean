import Harness.Proofs.Controller.ParsePick
import Harness.Proofs.Controller.ParseStores
import Harness.Proofs.Controller.UtfState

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
variable [DataModel σ] {cnt size calls idx seen next off : Nat}
  {ch tag : UInt8} {name body rest : Bytes} {keys olds : List Bytes}
  {item : Harness.Item} {batch todo : List Harness.Item} {call : Harness.Call}

def splitAtTag (tag : UInt8) := if tag = 7 then 0x578 else 0x607

omit [Bindings] in
theorem validTag (x : UInt8) : (x.toBitVec == 7) = decide (x = 7) := by
  by_cases h : x = 7
  · rw [h]; rfl
  · rw [decide_eq_false h]
    exact beq_eq_false_iff_ne.mpr (fun e => h (UInt8.toBitVec_inj.mp e))

theorem classify (pc : Site parseCode s 0x545) (v : gpr s 0 = tag.toBitVec.setWidth 64)
    (ok : tag.toNat ≤ 7) :
    ∃ t, Compiled.Cursor parseCode s t (splitAtTag tag) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ea,fa⟩ := at545 (Compiled.start pc)
  obtain ⟨b,pb,eb⟩ := at548 pa
  rw [fa,dword,v,UTF8.byte32,natWord32 (by omega),decide_eq_true ok] at pb
  obtain ⟨c,pc,ec,fc⟩ := at570 pb
  obtain ⟨t,pt,et⟩ := at572 pc
  rw [fc,octet,eb,ea,v,octet_wide,validTag] at pt
  refine ⟨t,?_,et.trans (ec.trans (eb.trans ea))⟩
  unfold splitAtTag
  by_cases hit : tag = 7
  · rw [ite_eq_left hit]; rw [decide_eq_true hit] at pt; exact pt
  · rw [ite_eq_right hit]; rw [decide_eq_false hit] at pt; exact pt

variable [Separate σ]

theorem storeTag (p : Active img s 0x541) (f : parseCode.found img)
    (l : TagAt s size cnt idx pos calls seen tag) (r : InBounds size cnt idx pos calls seen)
    (ok : tag.toNat ≤ 7) :
    ∃ t, Flow img s t (splitAtTag tag) (fields idx 0) ∧
      TagAt t size cnt idx pos calls seen tag ∧
      memLoad t.external (field idx 0) 32 = word32 tag.toNat := by
  have address : gpr s 1 + (gpr s 10 <<< 0) + 0 = field idx 0 := by
    rw [l.row,l.items,rowZero]
  obtain ⟨a,w⟩ := at541 (p.atPc.site f) (by rw [address]; exact rowPort p.space r.limit (by decide))
  rw [address] at w
  have flow := p.setField w r.limit
  obtain ⟨t,pt,et⟩ := classify (flow.atEnd.atPc.site f) (tag := tag)
    (by rw [w.regs,l.value]) ok
  refine ⟨t,flow.join (flow.atEnd.same pt et),l.same (et.trans w.regs),?_⟩
  rw [pt.mem,load w (by decide) (by decide),dword,l.value,UTF8.byte32]

theorem decodeTag (p : Active img s 0x520) (f : parseCode.found img)
    (l : Loop s size cnt idx pos calls seen) (r : InBounds size cnt idx pos calls seen)
    (bytes : Suffix s pos size (tag :: rest)) (ok : tag.toNat ≤ 7) :
    ∃ t, Flow img s t (splitAtTag tag) (fields idx 0) ∧
      TagAt t size cnt idx pos calls seen tag ∧
      memLoad t.external (field idx 0) 32 = word32 tag.toNat := by
  obtain ⟨a,pa,ea⟩ := available (p.atPc.site f) l r
  have entry := p.same (p := fields idx 0) pa ea
  obtain ⟨b,pb,q,tagged⟩ := pick entry.atEnd f (l.same ea) r
    (bytes.move entry.patch (fieldSafe _ _))
  obtain ⟨t,pt,regs,val⟩ := storeTag q f tagged r ok
  exact ⟨t,entry.join ((Flow.mk q (.parser pb.encoded) (.still pb.mem)).join pt),regs,val⟩

end Parsing

end JobChannel.Controller
