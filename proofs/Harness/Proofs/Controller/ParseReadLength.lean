import Harness.Proofs.Controller.ParseRegisters
import Harness.Proofs.Controller.ParseLenSites
import Harness.Proofs.Controller.ParseFlow
import Harness.Proofs.Controller.ParseSuffix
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

section
omit [Bindings] translation events [MemoryModel σ] [DataModel σ]

theorem LengthAt.keep (l : LengthAt s size cnt idx pos calls seen tag)
    (h : ∀ j ∈ ([7,9,14,10,11,3,6,12,15] : List Reg), gpr t j = gpr s j)
    (v : gpr t 0 = gpr s 0) (r : gpr t 1 = gpr s 1) :
    LengthAt t size cnt idx pos calls seen tag :=
  ⟨l.toLoop.preserved h,v.trans l.value,r.trans l.row⟩

theorem availableBytes (total : gpr s 7 = word size) (current : gpr s 3 = word pos)
    (lt : pos ≤ size) (small : size < 2^32) (ea : gpr a = setReg (gpr s) 2 ((dword s 7).setWidth 64))
    (eb : gpr b = setReg (gpr a) 2 ((dword a 2 - dword a 3).setWidth 64)) :
    dword b 2 = word32 (size-pos) := by
  have ax : gpr a 2 = word size := by rw [ea,fullword total small]; rfl
  have bx : gpr a 3 = word pos := by rw [ea]; exact current
  rw [dword,eb,subword ax small,subword bx (by omega),UTF8.lower lt (by omega)]
  change ((word32 (size-pos)).setWidth 64).setWidth 32 = _
  rw [widen32 (by omega),shrink32 (by omega)]
end

theorem needFour (pc : Site parseCode s 0x57a)
    (l : LengthAt s size cnt idx pos calls seen tag) (fit : pos+4 ≤ size)
    (small : size < 2^32) :
    ∃ t, Compiled.Cursor parseCode s t 0x583 ∧ LengthAt t size cnt idx pos calls seen tag ∧
      gpr t 4 = gpr s 4 ∧ gpr t 5 = gpr s 5 := by
  obtain ⟨a,pa,ea⟩ := at57a (Compiled.start pc)
  obtain ⟨b,pb,eb⟩ := at57c pa
  obtain ⟨c,pc,ec,fc⟩ := at57e pb
  obtain ⟨t,pt,et⟩ := at581 pc
  have e := availableBytes l.total l.offset (by omega) small ea eb
  rw [fc,e,natWord32 (by omega),decide_eq_false (by omega)] at pt
  refine ⟨t,pt,l.keep ?_ ?_ ?_,?_,?_⟩
  · intro j ok
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ok
    rcases ok with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [et,ec,eb,ea] <;> rfl
  all_goals rw [et,ec,eb,ea]; rfl

theorem readLength (p : Active img s 0x57a) (f : parseCode.found img)
    (l : LengthAt s size cnt idx pos calls seen tag)
    (src : Suffix s pos size (le32 n ++ rest)) (small : n < 2^32) :
    ∃ t, Flow img s t 0x589 locals ∧ LengthAt t size cnt idx pos calls seen tag ∧
      gpr t 13 = word n := by
  have sizeOk := sizeLimit src.bound
  have e := src.endAt
  rw [List.length_append,show (le32 n).length = 4 from rfl] at e
  obtain ⟨a,pa,la,sp,bp⟩ := needFour (p.atPc.site f) l (by omega) sizeOk
  obtain ⟨b,pb,eb⟩ := at583 pa
  have addr : gpr b 2 + (gpr b 11 <<< 0) + 0 = bump replyAddr pos := by
    rw [eb,fullword la.offset (by omega)]
    change word pos + (gpr a 11 <<< 0) + 0 = _
    rw [la.reply,indexed]
  have ok := (Binary.Change.still (lo := 0) (hi := 0) pb.mem).read
    (src.read p.space 4 (by rw [List.length_append,show (le32 n).length = 4 from rfl]; omega))
  obtain ⟨t,pt,et⟩ := at585 pb (by rw [addr]; exact ok)
  rw [addr,pb.mem,src.little small,widen32 small] at et
  refine ⟨t,p.read pt ?_ ?_,la.keep ?_ ?_ ?_,?_⟩
  · rw [et,eb]; exact sp
  · rw [et,eb]; exact bp
  · intro j ok'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ok'
    rcases ok' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [et,eb] <;> rfl
  · rw [et,eb]; rfl
  · rw [et,eb]; rfl
  · rw [et]; rfl

end Parsing

end JobChannel.Controller
