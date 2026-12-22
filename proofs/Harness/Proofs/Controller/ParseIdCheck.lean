import Harness.Proofs.Controller.ParseIdHeader
import Harness.Proofs.Controller.ParseReadLength
import Harness.Proofs.Controller.ParseSpaceSites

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

omit [Bindings] in
private theorem range (ok : JobChannel.fits Harness.idMax n) :
    decide (((((word n + -65#64).setWidth 32).setWidth 64).setWidth 8).toNat < 192) = false := by
  have h : 0 < n ∧ n ≤ 64 := ok
  rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth,BitVec.toNat_setWidth,
    BitVec.toNat_add,natWord (by omega)]
  have d : (-65#64).toNat = 2^64 - 65 := by decide
  rw [d]; exact decide_eq_false (by omega)

theorem idCheck (p : Active img s 0x61e) (f : parseCode.found img)
    (l : LengthAt s size cnt idx pos calls seen tag) (v : gpr s 13 = word n)
    (ok : JobChannel.fits Harness.idMax n) :
    ∃ t, Flow img s t 0x62e locals ∧ LengthAt t size cnt idx pos calls seen tag ∧
      gpr t 13 = word n ∧ octet t 8 = 0 := by
  obtain ⟨a,pa,ea⟩ := at61e (p.start f)
  obtain ⟨b,pb,eb⟩ := at622 pa
  obtain ⟨c,pc,ec,fc⟩ := at625 pb
  obtain ⟨t,pt,et⟩ := at628 pc
  rw [v] at ea
  have good : cond c 2 = false := by rw [fc,octet,eb,ea]; exact range ok
  rw [good] at pt
  refine ⟨t,p.read pt ?_ ?_,l.keep ?_ ?_ ?_,?_,?_⟩
  · rw [et,ec,eb,ea]; rfl
  · rw [et,ec,eb,ea]; rfl
  · intro j ok'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ok'
    rcases ok' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [et,ec,eb,ea] <;> rfl
  · rw [et,ec,eb,ea]; rfl
  · rw [et,ec,eb,ea]; rfl
  · rw [et,ec,eb,ea]; exact v
  · rw [octet,et,ec,eb,BitVec.xor_self]; rfl

theorem idSpace (p : Active img s 0x631) (f : parseCode.found img)
    (l : LengthAt s size cnt idx pos calls seen tag) (v : gpr s 13 = word n)
    (fit : JobChannel.fits Harness.idMax n) (bound : pos+n ≤ size)
    (limit : size < 2^32) (capacity : seen < 4096) :
    ∃ t, Compiled.Cursor parseCode s t 0x651 ∧ Active img t 0x651 ∧
      LengthAt t size cnt idx pos n seen tag ∧ gpr t 13 = word n := by
  obtain ⟨a,pa,ea⟩ := at631 (p.start f)
  have small : n ≤ 64 := fit.2
  rw [octet,v,lowByte (by omega),widenByte (by omega)] at ea
  obtain ⟨b,pb,eb⟩ := at635 pa
  obtain ⟨c,pc,ec⟩ := at637 pb
  obtain ⟨d,pd,ed,fd⟩ := at639 pc
  obtain ⟨e,pe,ee⟩ := at63b pd
  have total : gpr a 7 = word size := by rw [ea]; exact l.total
  have cur : gpr a 3 = word pos := by rw [ea]; exact l.offset
  have left := availableBytes total cur (by omega) limit eb ec
  have arg : gpr c 6 = word n := by rw [ec,eb,ea]; rfl
  rw [fd,left,subword arg (by omega),natWord32 (by omega),natWord32 (by omega),
    decide_eq_false (by omega)] at pe
  obtain ⟨g,pg,eg,fg⟩ := at63d pe
  obtain ⟨t,pt,et⟩ := at644 pg
  have used : gpr e 12 = word seen := by rw [ee,ed,ec,eb,ea]; exact l.used
  rw [fg,subword used (by omega),natWord32 (by omega),decide_eq_true (by omega)] at pt
  refine ⟨t,pt,(p.read (p := locals) pt ?_ ?_).atEnd,⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩,?_⟩
  all_goals rw [et,eg,ee,ed,ec,eb,ea]
  · rfl
  · rfl
  · exact l.total
  · exact l.count
  · exact l.index
  · exact l.items
  · exact l.reply
  · exact l.offset
  · rfl
  · exact l.used
  · exact l.pending
  · exact l.value
  · exact l.row
  · exact v

end Parsing

end JobChannel.Controller
