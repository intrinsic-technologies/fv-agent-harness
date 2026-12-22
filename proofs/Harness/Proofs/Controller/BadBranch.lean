import Harness.Proofs.Controller.BadExit
import Harness.Proofs.Controller.BadShortSites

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

variable {tool : Harness.Tool} {stage : Limit} {offset height len : Nat}
  {more tail candidate pad after : Bytes} {m w y₀ z : X86.State σ}
open _root_.JobChannel.Harness

variable [StackModel σ]

theorem fail524 (p : Active img s 0x524) (f : parseCode.found img)
    (flag : octet s 15 = 0) : BadRow img s := by
  obtain ⟨a,pa,ea⟩ := at524 (p.start f)
  rw [BitVec.xor_self] at ea
  obtain ⟨b,pb,eb,fb⟩ := at526 pa
  obtain ⟨c,pc,ec⟩ := at528 pb
  have zero : cond b 5 = false := by rw [fb,octet,ea]; rfl
  rw [zero] at pc
  obtain ⟨t,pt,et⟩ := at52a pc
  have path := p.read (p := locals) pt (by rw [et,ec,eb,ea]; rfl) (by rw [et,ec,eb,ea]; rfl)
  exact (pendingFail path.atEnd (by rw [octet,et,ec,eb,ea]; exact flag)).before path

omit [StackModel σ] in
theorem fail54a (p : Active img s 0x54a) (f : parseCode.found img)
    (flag : octet s 15 = 0) : BadRow img s := by
  obtain ⟨a,pa,ea⟩ := at54a (p.start f)
  rw [BitVec.xor_self] at ea
  obtain ⟨b,pb,eb⟩ := at54c pa
  obtain ⟨c,pc,ec,fc⟩ := at54e pb
  obtain ⟨t,pt,et⟩ := at550 pc
  have zero : cond c 4 = true := by rw [fc,octet,eb,ea]; rfl
  rw [zero] at pt
  have path := p.read (p := locals) pt (by rw [et,ec,eb,ea]; rfl) (by rw [et,ec,eb,ea]; rfl)
  exact (pendingFail path.atEnd (by rw [octet,et,ec,eb,ea]; exact flag)).before path

theorem fail7f1 (p : Active img s 0x7f1) (f : parseCode.found img)
    (flag : octet s 15 = 0) (no : octet s 8 = 0) : BadRow img s := by
  obtain ⟨a,pa,ea,fa⟩ := at7f1 (p.start f)
  obtain ⟨t,pt,et⟩ := at7f4 pa
  have zero : cond a 4 = true := by rw [fa,no]; rfl
  rw [zero] at pt
  have path := p.same (p := locals) pt (et.trans ea)
  exact (fail524 path.atEnd f (by rw [octet,et,ea]; exact flag)).before path

theorem fail649 (p : Active img s 0x649) (f : parseCode.found img)
    (flag : octet s 15 = 0) (no : octet s 8 = 0) : BadRow img s := by
  obtain ⟨a,pa,ea⟩ := at649 (p.start f) (by rw [p.bp]; exact p.space.stack.read _ _)
  obtain ⟨t,pt,et⟩ := at64c pa
  have path := p.read (p := locals) pt (by rw [et,ea]; rfl) (by rw [et,ea]; rfl)
  exact (fail7f1 path.atEnd f (by rw [octet,et,ea]; exact flag)
    (by rw [octet,et,ea]; exact no)).before path

end Parsing

end JobChannel.Controller
