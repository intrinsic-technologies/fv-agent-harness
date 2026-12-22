import Harness.Proofs.Controller.ParseReadLength
import Harness.Proofs.Controller.ParseTag
import Harness.Proofs.Controller.ParseArgSites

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

theorem checkLength (h : Site parseCode s 0x596)
    (l : LengthAt s size cnt idx pos calls seen tag) (v : gpr s 13 = word n)
    (positive : 0 < n) (fit : pos+n ≤ size) (small : size < 2^32) :
    ∃ t, Compiled.Cursor parseCode s t 0x5a2 ∧ Loop t size cnt idx pos calls seen ∧
      gpr t 13 = word n ∧ gpr t 0 = tag.toBitVec.setWidth 64 ∧
      gpr t 4 = gpr s 4 ∧ gpr t 5 = gpr s 5 := by
  obtain ⟨a,pa,ea⟩ := at596 (Compiled.start h)
  obtain ⟨b,pb,eb⟩ := at598 pa
  obtain ⟨c,pc,ec⟩ := at59a pb
  obtain ⟨d,pd,ed,fd⟩ := at59e pc
  obtain ⟨t,pt,et⟩ := at5a0 pd
  have ax : gpr a 1 = word size := by rw [ea,fullword l.total small]; rfl
  have bx : gpr a 3 = word pos := by rw [ea]; exact l.offset
  have left : dword c 1 = word32 (size-pos) := by
    rw [dword,ec,eb,subword ax small,subword bx (by omega),UTF8.lower (by omega) (by omega)]
    change ((word32 (size-pos)).setWidth 64).setWidth 32 = _
    rw [widen32 (by omega),shrink32 (by omega)]
  have len : gpr b 13 = word n := by rw [eb,ea]; exact v
  have minus : word n + -1#64 = word (n-1) := by
    rw [BitVec.add_neg_eq_sub]
    exact BitVec.ofNat_sub_ofNat_of_le n 1 (by decide) positive
  have check : dword c 2 = word32 (n-1) := by
    rw [dword,ec,len,minus,shrink32 (by omega),widen32 (by omega)]
    exact shrink32 (by omega)
  rw [fd,check,left,natWord32 (by omega),natWord32 (by omega),decide_eq_true (by omega)] at pt
  refine ⟨t,pt,l.toLoop.preserved ?_,?_,?_,?_,?_⟩
  · intro j ok
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ok
    rcases ok with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [et,ed,ec,eb,ea] <;> rfl
  · rw [et,ed,ec]; exact len
  · rw [et,ed,ec,eb,ea]; exact l.value
  all_goals rw [et,ed,ec,eb,ea]; rfl

theorem checkCap (h : Site parseCode s 0x5a2)
    (x : gpr s 0 = tag.toBitVec.setWidth 64) (v : gpr s 13 = word n)
    (cap : tag ≠ 7 → n ≤ Harness.argsMax) :
    ∃ t, Compiled.Cursor parseCode s t 0x5b3 ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ea,fa⟩ := at5a2 (Compiled.start h)
  obtain ⟨b,pb,eb⟩ := at5a4 pa
  rw [fa,octet,x,octet_wide,validTag] at pb
  by_cases msg : tag = 7
  · rw [decide_eq_true msg] at pb
    exact ⟨b,pb,eb.trans ea⟩
  rw [decide_eq_false msg] at pb
  have bound : n ≤ 65536 := cap msg
  obtain ⟨c,pc,ec,fc⟩ := at5a6 pb
  obtain ⟨t,pt,et⟩ := at5ad pc
  have e : gpr b 13 = word n := by rw [eb,ea]; exact v
  rw [fc,subword e (by omega),natWord32 (by omega),decide_eq_true bound] at pt
  exact ⟨t,pt,et.trans (ec.trans (eb.trans ea))⟩

end Parsing

end JobChannel.Controller
