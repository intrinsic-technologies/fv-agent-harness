import Harness.Proofs.Controller.ParseRegisters
import Harness.Proofs.Controller.ParseFlow
import Harness.Proofs.Controller.ParseSuffix
import Harness.Proofs.Controller.ParseLoopSites
import Harness.Proofs.Controller.ParseTagSites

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

theorem available (pc : Site parseCode s 0x520) (l : Loop s size cnt idx pos calls seen)
    (r : InBounds size cnt idx pos calls seen) :
    ∃ t, Compiled.Cursor parseCode s t 0x530 ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ea,fa⟩ := at520 (Compiled.start pc)
  obtain ⟨t,pt,et⟩ := at522 pa
  rw [fa,subword l.offset r.small,subword l.total (sizeLimit r.fit),
    ne32 r.space (sizeLimit r.fit)] at pt
  exact ⟨t,pt,et.trans ea⟩

theorem pick (p : Active img s 0x530) (f : parseCode.found img)
    (l : Loop s size cnt idx pos calls seen) (r : InBounds size cnt idx pos calls seen)
    (bytes : Suffix s pos size (tag :: rest)) :
    ∃ t, Compiled.Cursor parseCode s t 0x541 ∧ Active img t 0x541 ∧
      TagAt t size cnt idx pos calls seen tag := by
  obtain ⟨a,pa,ea⟩ := at530 (p.start f)
  obtain ⟨b,pb,eb⟩ := at533 pa
  obtain ⟨c,pc,ec⟩ := at537 pb
  obtain ⟨d,pd,ed⟩ := at53a pc
  have slot : gpr b 1 = word (16*idx) := by
    rw [eb,ea]
    change gpr s 14 <<< 4 = _
    rw [l.index,shift]
  have after : gpr c 2 = word (pos+1) := by
    have cur : gpr b 3 = word pos := by rw [eb,ea]; exact l.offset
    rw [ec,cur,successor]
    change ((word (pos+1)).setWidth 32).setWidth 64 = _
    rw [shrink32 r.inc,widen32 r.inc]
  have addr : gpr d 0 + (gpr d 11 <<< 0) + 0 = bump replyAddr pos := by
    have cur : gpr c 3 = word pos := by rw [ec,eb,ea]; exact l.offset
    have base : gpr d 11 = replyAddr := by rw [ed,ec,eb,ea]; exact l.reply
    rw [base,ed,fullword cur r.small]
    exact indexed pos
  have load : DataReadable d (bump replyAddr pos) 1 :=
    (Binary.Change.still (lo := 0) (hi := 0) pd.mem).read (bytes.read p.space 1 (by simp))
  obtain ⟨t,pt,et⟩ := at53c pd (by rw [addr]; exact load)
  rw [addr,pd.mem,bytes.first] at et
  have act := (p.read (p := locals) pt (by rw [et,ed,ec,eb,ea]; rfl)
    (by rw [et,ed,ec,eb,ea]; rfl)).atEnd
  refine ⟨t,pt,act,l.preserved ?_,?_,?_,?_⟩
  · intro j ok
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ok
    rcases ok with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [et,ed,ec,eb,ea] <;> rfl
  · rw [et]; rfl
  · rw [et,ed,ec]; exact slot
  · rw [et,ed]; exact after

end Parsing

end JobChannel.Controller
