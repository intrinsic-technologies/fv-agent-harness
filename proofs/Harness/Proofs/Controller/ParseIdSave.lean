import Harness.Proofs.Controller.ParseIdLocals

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

theorem readBelow (h : Binary.Change s t lo hi) (a : x.toNat+n/8 ≤ lo)
    (small : lo ≤ 2^64) : memLoad t.external x n = memLoad s.external x n := by
  apply memLoad_congr
  intro j lt
  unfold memByte
  rw [h.other]
  left
  rw [BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega

variable [Separate σ]

theorem idSave (p : Active img s 0x651) (f : parseCode.found img)
    (l : LengthAt s size cnt idx pos n seen tag) (v : gpr s 13 = word n)
    (tally : memLoad s.external tallySlot 32 = word32 calls)
    (small : pos < 2^32) (k : seen < 2^32) :
    ∃ t, Flow img s t 0x66a locals ∧ IdArgs t size cnt idx pos n tag ∧
      IdLocals t cnt calls seen n ∧ gpr t 12 = word seen := by
  obtain ⟨a,wa⟩ := at651 (p.atPc.site f) (by rw [p.bp]; exact p.space.stack.write _ _)
  rw [p.bp,v] at wa
  have pa : Flow img s a 0x655 locals := p.spill wa
  obtain ⟨b,wb⟩ := at655 (pa.atEnd.atPc.site f)
    (by rw [pa.atEnd.bp]; exact pa.atEnd.space.stack.write _ _)
  rw [pa.atEnd.bp,wa.regs,l.count] at wb
  have pb := pa.join (pa.atEnd.spill wb)
  obtain ⟨c,pc,ec⟩ := at659 (pb.atEnd.start f)
  obtain ⟨d,pd,ed⟩ := at65c pc
  obtain ⟨e,pe,ee⟩ := at65f pd
  have active := pb.extend pe (by rw [ee,ed,ec]; rfl) (by rw [ee,ed,ec]; rfl)
  have cur : gpr b 3 = word pos := by rw [wb.regs,wa.regs]; exact l.offset
  rw [fullword cur small] at ec
  have ptr : gpr c 9 = word pos := by rw [ec]; rfl
  have base : gpr c 11 = replyAddr := by rw [ec,wb.regs,wa.regs]; exact l.reply
  rw [ptr,base,BitVec.add_comm (word pos)] at ed
  have number : gpr d 12 = word seen := by rw [ed,ec,wb.regs,wa.regs]; exact l.used
  rw [fullword number k] at ee
  obtain ⟨g,wg⟩ := at662 (active.atEnd.atPc.site f)
    (by rw [active.atEnd.bp]; exact active.atEnd.space.stack.write _ _)
  have index : gpr e 2 = word seen := by rw [ee]; rfl
  rw [active.atEnd.bp,index] at wg
  have pg := active.join (active.atEnd.spill wg)
  obtain ⟨t,wt⟩ := at666 (pg.atEnd.atPc.site f)
    (by rw [pg.atEnd.bp]; exact pg.atEnd.space.stack.write _ _)
  have used : gpr g 12 = word seen := by rw [wg.regs,ee]; exact number
  rw [pg.atEnd.bp,subword used k] at wt
  refine ⟨t,pg.join (pg.atEnd.spill wt),⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · rw [wt.regs,wg.regs,ee,ed,ec,wb.regs,wa.regs]; exact l.value
  · rw [wt.regs,wg.regs,ee,ed,ec,wb.regs,wa.regs]; exact l.row
  · rw [wt.regs,wg.regs,ee,ed,ec]; exact cur
  · rw [wt.regs,wg.regs,ee,ed,ec,wb.regs,wa.regs]; exact l.tally
  · rw [wt.regs,wg.regs,ee,ed,ec,wb.regs,wa.regs]; exact l.total
  · rw [wt.regs,wg.regs,ee,ed]; rfl
  · rw [wt.regs,wg.regs,ee,ed,ec,wb.regs,wa.regs]; exact l.index
  · rw [wt.regs,wg.regs,ee,ed,ec,wb.regs,wa.regs]; exact l.pending
  · rw [readAbove wt.change (by decide) (by decide),readAbove wg.change (by decide) (by decide),
      pe.mem,readAbove wb.change (by decide) (by decide),readAbove wa.change (by decide) (by decide)]
    exact tally
  · rw [readBelow wt.change (by decide) (by decide),readAbove wg.change (by decide) (by decide),pe.mem]
    exact load wb (by decide) (by decide)
  · rw [readBelow wt.change (by decide) (by decide),readAbove wg.change (by decide) (by decide),
      pe.mem,readAbove wb.change (by decide) (by decide)]
    exact load wa (by decide) (by decide)
  · exact load wt (by decide) (by decide)
  · rw [readBelow wt.change (by decide) (by decide)]
    exact load wg (by decide) (by decide)
  · rw [wt.regs,used]

end Parsing

end JobChannel.Controller
