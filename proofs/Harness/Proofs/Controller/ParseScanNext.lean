import Harness.Proofs.Controller.ParseMatchSize
import Harness.Proofs.Controller.ParsePrevSites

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

theorem nextKey (h : Site parseCode s 0x688)
    (fp : gpr s 5 = basePtr) (space : Storage s)
    (num : memLoad s.external indexSlot 64 = word seen)
    (pointer : gpr s 10 = idByte k 1) (idx : gpr s 11 = word k)
    (lt : k < seen) (max : seen ≤ 4096) :
    ∃ t, Compiled.Cursor parseCode s t (if k+1 = seen then 0x6fe else 0x699) ∧
      Quiet s t ∧ gpr t 10 = idByte (k+1) 1 ∧ gpr t 11 = word (k+1) ∧
      (k+1 < seen → octet t 13 = 1) := by
  obtain ⟨a,pa,ea⟩ := at688 (Compiled.start h)
  obtain ⟨b,pb,eb⟩ := at68b pa
  have bp : gpr b 5 = basePtr := by rw [eb,ea]; exact fp
  have m := space.move (Binary.Change.still (lo := 0) (hi := 0) pb.mem)
  obtain ⟨c,pc,ec,fc,zc⟩ := at68f pb (by rw [bp]; exact m.stack.read _ _)
  obtain ⟨d,pd,ed,fd⟩ := at693 pc
  obtain ⟨t,pt,et⟩ := at697 pd
  rw [idx,successor] at ea
  have ptr : gpr a 10 = idByte k 1 := by rw [ea]; exact pointer
  rw [ptr,candidateStep] at eb
  have j : gpr b 11 = word (k+1) := by rw [eb,ea]; rfl
  rw [fd,zc,bp,pb.mem,show basePtr + (-72#64) = indexSlot from rfl,num,j] at pt
  refine ⟨t,?_,(((((Quiet.refl s).write ea).write eb).same ec).write ed).same et,
    by rw [et,ed,ec,eb]; rfl,by rw [et,ed,ec]; exact j,?_⟩
  case refine_2 =>
    intro more
    rw [bp,pb.mem,show basePtr + (-72#64) = indexSlot from rfl,num,j,
      natWord (by omega),natWord (by omega),decide_eq_true more] at fc
    rw [octet,et,ed,fc]; exact narrow 1 _
  by_cases eq : k+1 = seen
  · rw [ite_eq_left eq]
    rw [eq,beq_self_eq_true] at pt
    exact pt
  · rw [ite_eq_right eq]
    rw [beq_eq_false_iff_ne.mpr (distinct (by omega) (by omega) eq)] at pt
    exact pt

variable [StackModel σ]

theorem startScan (h : Site parseCode s 0x66a) (num : gpr s 12 = word seen)
    (limit : seen ≤ 4096) :
    ∃ t, Compiled.Cursor parseCode s t (if seen = 0 then 0x6fe else 0x699) ∧ Quiet s t ∧
      (seen ≠ 0 → gpr t 10 = idByte 0 1 ∧ gpr t 11 = word 0 ∧ octet t 13 = 1) := by
  obtain ⟨a,pa,ea,fa⟩ := at66a (Compiled.start h)
  obtain ⟨b,pb,eb⟩ := at66d pa
  rw [fa,subword num (idLimit limit)] at pb
  have same := ((Quiet.refl s).same ea).same eb
  by_cases eq : seen = 0
  · rw [ite_eq_left eq]; rw [eq] at pb
    exact ⟨b,pb,same,fun ne => (ne eq).elim⟩
  rw [ite_eq_right eq]
  rw [UTF8.nonzero (Nat.pos_of_ne_zero eq) (idLimit limit)] at pb
  obtain ⟨c,pc,ec⟩ := at673 pb
  obtain ⟨d,pd,ed⟩ := at676 pc
  obtain ⟨e,pe,ee⟩ := at67d pd
  obtain ⟨t,pt,et⟩ := at680 pe
  refine ⟨t,pt,(((same.write ec).write ed).write ee).same et,fun _ => ⟨?_,?_,?_⟩⟩
  · rw [et,ee,ed]; rfl
  · rw [et,ee,BitVec.xor_self]; rfl
  · rw [octet,et,ee,ed,ec]; exact narrow 1 _

end Parsing

end JobChannel.Controller
