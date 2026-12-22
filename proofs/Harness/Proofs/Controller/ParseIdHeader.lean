import Harness.Proofs.Controller.ParseKeys
import Harness.Proofs.Controller.ParseTag
import Harness.Proofs.Controller.ParseIdSites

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

theorem idLength (p : Active img s 0x607) (f : parseCode.found img)
    (l : TagAt s size cnt idx pos calls seen tag) (r : InBounds size cnt idx pos calls seen)
    (src : Suffix s (pos+1) size (n.toUInt8 :: rest)) (small : n < 256) :
    ∃ t, Flow img s t 0x619 locals ∧
      LengthAt t size cnt idx (pos+2) calls seen tag ∧ gpr t 13 = word n := by
  have room := src.endAt
  rw [List.length_cons] at room
  have high := sizeLimit r.fit
  obtain ⟨a,pa,ea,fa⟩ := at607 (p.start f)
  obtain ⟨b,pb,eb⟩ := at609 pa
  rw [fa,subword l.next r.inc,subword l.total high,ne32 (by omega) high] at pb
  obtain ⟨c,pc,ec⟩ := at60f pb
  obtain ⟨d,pd,ed⟩ := at612 pc
  have cur : gpr b 3 = word pos := by rw [eb,ea]; exact l.offset
  have follow : gpr c 2 = word (pos+1) := by rw [ec,eb,ea]; exact l.next
  rw [fullword follow r.inc] at ed
  have add : word32 pos + 2 = word32 (pos+2) := (BitVec.ofNat_add ..).symm
  rw [subword cur r.small,add,widen32 (by omega)] at ec
  have reply : gpr d 11 = replyAddr := by rw [ed,ec,eb,ea]; exact l.reply
  have address : gpr d 2 + (gpr d 11 <<< 0) + 0 = bump replyAddr (pos+1) := by
    rw [reply,ed]; exact indexed _
  have read := (Binary.Change.still (lo := 0) (hi := 0) pd.mem).read
    (src.read p.space 1 (by simp))
  obtain ⟨t,pt,et⟩ := at614 pd (by rw [address]; exact read)
  rw [address,pd.mem,src.first,widenByte small] at et
  have done : gpr t 13 = word n := by rw [et]; rfl
  refine ⟨t,p.read pt (by rw [et,ed,ec,eb,ea]; rfl) (by rw [et,ed,ec,eb,ea]; rfl),
    ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩,done⟩
  all_goals rw [et,ed,ec,eb,ea]
  · exact l.total
  · exact l.count
  · exact l.index
  · exact l.items
  · exact l.reply
  · rfl
  · exact l.tally
  · exact l.used
  · exact l.pending
  · exact l.value
  · exact l.row

variable [Separate σ]

theorem idSlot (p : Active img s 0x619) (f : parseCode.found img)
    (l : LengthAt s size cnt idx pos calls seen tag) (index : idx < 8)
    (n : seen < 2^32) :
    ∃ t, Flow img s t 0x61e (fields idx 4) ∧ gpr t = gpr s ∧
      memLoad t.external (field idx 4) 32 = word32 seen := by
  have addr : gpr s 1 + (gpr s 10 <<< 0) + 4 = field idx 4 := by
    rw [l.row,l.items]; exact rowField idx 4
  obtain ⟨t,w⟩ := at619 (p.atPc.site f) (by rw [addr]; exact rowPort p.space index (by decide))
  rw [addr,subword l.used n] at w
  exact ⟨t,p.setField w index,w.regs,load w (by decide) (by decide)⟩

end Parsing

end JobChannel.Controller
