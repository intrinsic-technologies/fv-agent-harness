import Harness.Proofs.Controller.ParseBody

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

def totalSlot : Word := basePtr + (-56#64)
def tallySlot : Word := basePtr + (-44#64)
def usedSlot : Word := basePtr + (-48#64)
def countSlot : Word := basePtr + (-64#64)
def indexSlot : Word := basePtr + (-72#64)

structure Saved (s : X86.State σ) (size cnt idx pos calls seen n : Nat) : Prop where
  total : memLoad s.external totalSlot 32 = word32 size
  tally : memLoad s.external tallySlot 32 = word32 calls
  used : memLoad s.external usedSlot 32 = word32 seen
  index : gpr s 14 = word idx
  offset : gpr s 3 = word pos
  count : gpr s 12 = word cnt
  length : gpr s 13 = word n
  pending : idx < cnt → (gpr s 15).setWidth 8 = 0

theorem textAddr (p : Active img s 0x5b3) (f : parseCode.found img)
    (l : Loop s size cnt idx pos calls seen) (v : gpr s 13 = word n)
    (lt : pos < 2^32) : ∃ t, Flow img s t 0x5b8 locals ∧
      Loop t size cnt idx pos calls seen ∧ gpr t 13 = word n ∧
      gpr t 0 = bump replyAddr pos := by
  obtain ⟨a,pa,ea⟩ := at5b3 (p.start f)
  obtain ⟨t,pt,et⟩ := at5b5 pa
  have eq : gpr a 0 = word pos := by rw [ea,fullword l.offset lt]; rfl
  have base : gpr a 11 = replyAddr := by rw [ea]; exact l.reply
  refine ⟨t,p.read pt (by rw [et,ea]; rfl) (by rw [et,ea]; rfl),
    l.preserved ?_,?_,?_⟩
  · intro j ok
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ok
    rcases ok with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [et,ea] <;> rfl
  · rw [et,ea]; exact v
  · rw [et,eq,base,BitVec.add_comm (word pos)]; rfl

variable [Separate σ]

theorem spill (p : Active img s 0x5b8) (f : parseCode.found img)
    (l : Loop s size cnt idx pos calls seen) (v : gpr s 13 = word n)
    (input : gpr s 0 = bump replyAddr pos)
    (small : size < 2^32) (c : calls < 2^32) (k : seen < 2^32) (len : n < 2^32) :
    ∃ t, Flow img s t 0x5cb locals ∧ Saved t size cnt idx pos calls seen n ∧
      gpr t 7 = bump replyAddr pos ∧ dword t 6 = word32 n := by
  obtain ⟨a,wa⟩ := at5b8 (p.atPc.site f) (by rw [p.bp]; exact p.space.stack.write _ _)
  rw [p.bp,subword l.total small] at wa
  have pa : Flow img s a 0x5bb locals := p.spill wa
  obtain ⟨b,pb,eb⟩ := at5bb (pa.atEnd.start f)
  have sa := pa.extend pb (by rw [eb]; rfl) (by rw [eb]; rfl)
  have r6 : gpr b 6 = word calls := by rw [eb,wa.regs]; exact l.tally
  obtain ⟨d,wd⟩ := at5be (sa.atEnd.atPc.site f)
    (by rw [sa.atEnd.bp]; exact sa.atEnd.space.stack.write _ _)
  rw [sa.atEnd.bp,subword r6 c] at wd
  have sd := sa.join (sa.atEnd.spill wd)
  obtain ⟨e,pe,ee⟩ := at5c1 (sd.atEnd.start f)
  have se := sd.extend pe (by rw [ee]; rfl) (by rw [ee]; rfl)
  have r12 : gpr e 12 = word seen := by rw [ee,wd.regs,eb,wa.regs]; exact l.used
  obtain ⟨g,wg⟩ := at5c4 (se.atEnd.atPc.site f)
    (by rw [se.atEnd.bp]; exact se.atEnd.space.stack.write _ _)
  rw [se.atEnd.bp,subword r12 k] at wg
  have sg := se.join (se.atEnd.spill wg)
  obtain ⟨t,pt,et⟩ := at5c8 (sg.atEnd.start f)
  have r9 : gpr g 9 = word cnt := by rw [wg.regs,ee,wd.regs,eb,wa.regs]; exact l.count
  have r0 : gpr a 0 = bump replyAddr pos := by rw [wa.regs]; exact input
  have r13 : gpr d 13 = word n := by rw [wd.regs,eb,wa.regs]; exact v
  refine ⟨t,sg.extend pt (by rw [et]; rfl) (by rw [et]; rfl),⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · rw [pt.mem,load32Below wg.change (by decide) (by decide),pe.mem,
      load32Below wd.change (by decide) (by decide),pb.mem]
    exact load wa (by decide) (by decide)
  · rw [pt.mem,readAbove wg.change (by decide) (by decide),pe.mem]
    exact load wd (by decide) (by decide)
  · rw [pt.mem]; exact load wg (by decide) (by decide)
  · rw [et,wg.regs,ee,wd.regs,eb,wa.regs]; exact l.index
  · rw [et,wg.regs,ee,wd.regs,eb,wa.regs]; exact l.offset
  · rw [et,r9]; rfl
  · rw [et,wg.regs,ee]; exact r13
  · rw [et,wg.regs,ee,wd.regs,eb,wa.regs]; exact l.pending
  · rw [et,wg.regs,ee,wd.regs,eb,r0]; rfl
  · rw [dword,et,wg.regs,ee,fullword r13 len]; exact shrink32 len

end Parsing

end JobChannel.Controller
