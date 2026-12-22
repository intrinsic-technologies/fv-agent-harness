import Harness.Proofs.Controller.ParseAdvanceSites
import Harness.Proofs.Controller.ParseRegisters
import Harness.Proofs.Controller.ParseFlow
import Harness.Proofs.Controller.ParseReload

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

def rowPC (idx cnt : Nat) := if idx = cnt then 0x7ff else 0x520

variable [StackModel σ]

theorem advance (p : Active img s 0x556) (f : parseCode.found img)
    (l : Loop s size cnt idx pos calls seen) (more : idx < cnt) (small : cnt ≤ 8) :
    ∃ t, Compiled.Cursor parseCode s t (rowPC (idx+1) cnt) ∧ Active img t (rowPC (idx+1) cnt) ∧
      Loop t size cnt (idx+1) pos calls seen ∧ (idx+1 = cnt → octet t 15 = 1) := by
  obtain ⟨a,pa,ea⟩ := at556 (p.start f)
  rw [l.index,successor] at ea
  obtain ⟨b,pb,eb,fb,zb⟩ := at559 pa
  obtain ⟨c,pc,ec,fc⟩ := at55c pb
  obtain ⟨d,pd,ed⟩ := at560 pc
  have index : gpr a 14 = word (idx+1) := by rw [ea]; rfl
  have total : gpr a 9 = word cnt := by rw [ea]; exact l.count
  rw [index,total,natWord (by omega),natWord (by omega)] at fb
  rw [fc,zb,index,total] at pd
  have after : Loop d size cnt (idx+1) pos calls seen := by
    constructor <;> rw [ed,ec,eb,ea]
    · exact l.total
    · exact l.count
    · rfl
    · exact l.items
    · exact l.reply
    · exact l.offset
    · exact l.tally
    · exact l.used
    · intro unfinished
      rw [fb,decide_eq_true unfinished]; exact narrow 0 _
  by_cases last : idx+1 = cnt
  · rw [beq_iff_eq.mpr (congrArg word last)] at pd
    obtain ⟨t,pt,et⟩ := at562 pd
    have flag : octet t 15 = 1 := by
      rw [octet,et,ed,ec,fb,decide_eq_false (by omega)]
      exact narrow 1 _
    rw [rowPC,ite_eq_left last]
    exact ⟨t,pt,(p.read (p := locals) pt (by rw [et,ed,ec,eb,ea]; rfl)
      (by rw [et,ed,ec,eb,ea]; rfl)).atEnd,after.same et,fun _ => flag⟩
  · rw [beq_eq_false_iff_ne.mpr (distinct (by omega) (by omega) last)] at pd
    rw [rowPC,ite_eq_right last]
    exact ⟨d,pd,(p.read (p := locals) pd (by rw [ed,ec,eb,ea]; rfl)
      (by rw [ed,ec,eb,ea]; rfl)).atEnd,after,fun h => (last h).elim⟩

end Parsing

end JobChannel.Controller
