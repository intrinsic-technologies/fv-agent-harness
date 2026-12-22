import Harness.Proofs.Controller.ParseRecordLength
import Harness.Proofs.Controller.ParseCallsSites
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

variable [StackModel σ]

theorem afterId (p : Active img s 0x7d5) (f : parseCode.found img)
    (l : IdLocals s cnt calls k n) (r : Complete s size cnt idx pos n k tag)
    (small : pos+n < 2^32) (few : calls+1 < 2^32) :
    ∃ t, Compiled.Cursor parseCode s t 0x57a ∧ Active img t 0x57a ∧
      LengthAt t size cnt idx (pos+n) (calls+1) (k+1) tag := by
  obtain ⟨a,pa,ea⟩ := at7d5 (p.start f)
  rw [subword r.offset (by omega),subword r.len (by omega),
    show word32 pos + word32 n = word32 (pos+n) from (BitVec.ofNat_add ..).symm,widen32 small] at ea
  have frame : gpr a 5 = basePtr := by rw [ea]; exact p.bp
  have sa := p.space.move (Binary.Change.still (lo := 0) (hi := 0) pa.mem)
  obtain ⟨b,pb,eb⟩ := at7d7 pa (by rw [frame]; exact sa.stack.read _ _)
  rw [frame,pa.mem,show basePtr + (-44#64) = tallySlot from rfl,l.tally,widen32 (by omega)] at eb
  obtain ⟨c,pc,ec⟩ := at7da pb
  have tally : gpr b 6 = word calls := by rw [eb]; rfl
  rw [subword tally (by omega),inc32 few] at ec
  obtain ⟨d,pd,ed⟩ := at7dc pc
  have bp : gpr d 5 = basePtr := by rw [ed,ec,eb]; exact frame
  have sd := p.space.move (Binary.Change.still (lo := 0) (hi := 0) pd.mem)
  obtain ⟨e,pe,ee⟩ := at7df pd (by rw [bp]; exact sd.stack.read _ _)
  rw [bp,pd.mem,show basePtr + (-64#64) = countSlot from rfl,l.count] at ee
  obtain ⟨g,pg,eg⟩ := at7e3 pe
  obtain ⟨h,ph,eh⟩ := at7ea pg
  obtain ⟨j,pj,ej,fj⟩ := at7f1 ph
  obtain ⟨m,pm,em⟩ := at7f4 pj
  have ok : octet h 8 = 1 := by rw [octet,eh,eg,ee,ed]; exact narrow 1 _
  rw [fj,ok] at pm
  obtain ⟨t,pt,et⟩ := at7fa pm
  have post := p.read (p := locals) pt
    (by rw [et,em,ej,eh,eg,ee,ed,ec,eb,ea]; rfl)
    (by rw [et,em,ej,eh,eg,ee,ed,ec,eb,ea]; rfl)
  refine ⟨t,pt,post.atEnd,⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩⟩ <;>
    rw [et,em,ej,eh,eg,ee,ed,ec,eb,ea]
  · exact r.size
  · rfl
  · exact r.index
  · rfl
  · rfl
  · rfl
  · rfl
  · exact r.used
  · exact r.pending
  · exact r.value
  · exact r.row

end Parsing

end JobChannel.Controller
