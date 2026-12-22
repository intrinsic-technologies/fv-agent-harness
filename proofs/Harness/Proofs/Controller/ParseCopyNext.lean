import Harness.Proofs.Controller.ParseCopyStart
import Harness.Proofs.Controller.ParseAllowed
import Harness.Proofs.Controller.ParseProgressSites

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

theorem copyNext (p : Active img s 0x73f) (f : parseCode.found img)
    (h : gpr s 13 = word (i+1)) (len : gpr s 6 = word n)
    (neg : gpr s 10 = -word n) (slot : gpr s 11 = word (65*k))
    (q : Quiet origin s) (lt : i < n) (small : n < 2^64) :
    ∃ t, Compiled.Cursor parseCode s t (copyPC (i+1) n) ∧ Writer img origin k n (i+1) t := by
  obtain ⟨a,pa,ea,fa⟩ := at73f (p.start f)
  obtain ⟨b,pb,eb⟩ := at742 pa
  obtain ⟨c,pc,ec⟩ := at746 pb
  obtain ⟨d,pd,ed⟩ := at74a pc
  obtain ⟨e,pe,ee⟩ := at74d pd
  obtain ⟨g,pg,eg,fg⟩ := at750 pe
  obtain ⟨t,pt,et⟩ := at754 pg
  have idx : gpr b 13 = word (i+1) := by rw [eb,ea]; exact h
  have base : gpr b 10 = -word n := by rw [eb,ea]; exact neg
  rw [idx,base] at ec
  have cursor : gpr d 13 = word (i+1) := by rw [ed,ec]; exact idx
  rw [cursor,successor] at ee
  have final : cond g 4 = decide (i+1 = n) := by
    rw [fg,ee,ed,ec]
    exact endTest (i := i+1) (by omega) small
  rw [final] at pt
  have step : Compiled.Cursor parseCode s t (copyPC (i+1) n) := by
    simpa only [copyPC,decide_eq_true_eq] using pt
  have stable := (((((((Quiet.refl s).same ea).write eb).write ec).write ed).write ee).same eg).same et
  have atEnd := (p.read (p := locals) step (stable 4 (by decide)) (stable 5 (by decide))).atEnd
  refine ⟨t,step,atEnd,q.then stable,?_,?_,(stable 6 (by decide)).trans len,?_,?_⟩
  · rw [et,eg,ee,ed,ec,eb,ea]; exact slot
  · rw [et,eg,ee,ed,ec]; exact base
  · rw [et,eg,ee]; rfl
  · intro more
    rw [h,len,natWord (by omega),natWord small,decide_eq_true more] at fa
    rw [octet,et,eg,ee,ed,ec,eb,fa]; exact narrow 1 _

end Parsing

end JobChannel.Controller
