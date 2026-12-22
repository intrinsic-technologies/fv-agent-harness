import Harness.Proofs.Controller.ParseDoneSites
import Harness.Proofs.Controller.ParseRegisters
import Harness.Proofs.Controller.ParseFlow
import Harness.Proofs.Controller.ParseHeader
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
variable [DataModel σ] {cnt size calls idx seen off : Nat}
  {ch tag : UInt8} {name body rest : Bytes} {keys olds : List Bytes}
  {item : Harness.Item} {batch todo : List Harness.Item} {call : Harness.Call}

def result (calls : Nat) : Word := if calls = 0 then 0 else 4

variable [StackModel σ]

theorem classifyCalls (p : Active img s 0x7ff) (f : parseCode.found img)
    (tally : gpr s 6 = word calls) (few : calls < 2^32) :
    ∃ t, Compiled.Cursor parseCode s t 0x817 ∧ gpr t 0 = result calls ∧
      Keep s t [0,1] := by
  obtain ⟨a,pa,ea⟩ := at7ff (p.start f)
  obtain ⟨b,pb,eb,fb⟩ := at801 pa
  obtain ⟨c,pc,ec⟩ := at803 pb
  obtain ⟨d,pd,ed⟩ := at806 pc
  obtain ⟨e,pe,ee⟩ := at809 pd
  obtain ⟨t,pt,et⟩ := at80e pe
  rw [BitVec.xor_self] at ea
  have value : gpr a 6 = word calls := by rw [ea]; exact tally
  rw [subword value few] at fb
  rw [fb] at ec
  refine ⟨t,pt,?_,?_⟩
  · rw [et,ee,ed,dword,ec,eb,ea,result]
    simp only [setReg,↓reduceIte,show (0:Reg) ≠ 1 by decide]
    by_cases zero : calls = 0
    · rw [zero]; decide +kernel
    · rw [ite_eq_right zero,UTF8.nonzero (Nat.pos_of_ne_zero zero) few]; decide +kernel
  · intro j free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [et,ee,ed,ec,eb,ea]
    simp only [setReg,free.1,free.2,↓reduceIte]

theorem conclude (p : Active img s 0x7ff) (f : parseCode.found img)
    (l : Loop s size cnt cnt size calls seen) (flag : octet s 15 = 1)
    (few : calls < 2^32) (stack : Upper s savedSP vs) :
    ∃ t, Compiled.Cursor parseCode s t 0x827 ∧ FrameAt img t 0x827 0 vs ∧
      stackPtr t = savedSP ∧ gpr t 0 = result calls := by
  obtain ⟨a,pa,val,keep⟩ := classifyCalls p f l.tally few
  obtain ⟨b,pb,eb,fb⟩ := at817 pa
  obtain ⟨c,pc,ec⟩ := at819 pb
  have done : cond b 5 = false := by
    rw [fb,dword,dword,keep 3 (by decide),keep 7 (by decide),l.offset,l.total,beq_self_eq_true]
    rfl
  rw [done] at ec
  obtain ⟨d,pd,ed,fd⟩ := at81c pc
  obtain ⟨e,pe,ee⟩ := at820 pd
  have bit : octet c 15 = 1 := by rw [octet,ec,eb]; exact (congrArg (fun x : Word =>
    x.setWidth 8) (keep 15 (by decide))).trans flag
  have good : cond d 4 = false := by rw [fd,bit]; rfl
  rw [good] at ee
  obtain ⟨t,pt,et⟩ := at823 pe
  have sp : stackPtr t = savedSP := by
    change gpr t 4 = _
    rw [et,ee,ed,ec,eb]
    change gpr a 4 + 40 = savedSP
    rw [keep 4 (by decide),p.sp]; rfl
  have bank : Bank t 0 vs := by
    constructor <;> rw [sp]
    · exact (by decide : floor ≤ savedSP.toNat)
    · exact stack.move (Binary.Change.still (lo := 0) (hi := savedSP.toNat) pt.mem) (Nat.le_refl _)
  refine ⟨t,pt,⟨p.atPc.advance pt,bank⟩,sp,?_⟩
  have a0 : dword b 0 = (result calls).setWidth 32 := by rw [dword,eb,val]
  have b0 : gpr c 0 = ((result calls).setWidth 32).setWidth 64 := by rw [ec,a0]; rfl
  have c0 : dword d 0 = (((result calls).setWidth 32).setWidth 64).setWidth 32 := by
    rw [dword,ed,b0]
  rw [et,ee,c0,result]
  by_cases zero : calls = 0
  · rw [ite_eq_left zero]; rfl
  · rw [ite_eq_right zero]; rfl

end Parsing

end JobChannel.Controller
