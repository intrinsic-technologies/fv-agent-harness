import Harness.Proofs.Controller.ParseSpill
import Harness.Proofs.Controller.ParseRestoreSites
import Harness.Proofs.Controller.ParseNextSites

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

theorem reload (p : Active img s 0x5d0) (f : parseCode.found img)
    (save : Saved s size cnt idx pos calls seen n) (ok : gpr s 0 = v)
    (small : size < 2^32) (c : calls < 2^32) (k : seen < 2^32) :
    ∃ t, Flow img s t 0x5eb locals ∧ Loop t size cnt idx pos calls seen ∧
      gpr t 13 = word n ∧ gpr t 0 = v := by
  obtain ⟨a,pa,ea⟩ := at5d0 (p.start f) (by rw [p.bp]; exact p.space.stack.read _ _)
  rw [p.bp,show basePtr + (-44#64) = tallySlot from rfl,save.tally,widen32 c] at ea
  obtain ⟨b,pb,eb⟩ := at5d3 pa
  obtain ⟨q,pq,eq⟩ := at5da pb
  obtain ⟨d,pd,ed⟩ := at5e1 pq
  have cntBefore : gpr q 12 = word cnt := by rw [eq,eb,ea]; exact save.count
  rw [cntBefore] at ed
  have bpd : gpr d 5 = basePtr := by rw [ed,eq,eb,ea]; exact p.bp
  have sd := p.space.move (Binary.Change.still (lo := 0) (hi := 0) pd.mem)
  obtain ⟨e,pe,ee⟩ := at5e4 pd (by rw [bpd]; exact sd.stack.read _ _)
  rw [bpd,show basePtr + (-48#64) = usedSlot from rfl,pd.mem,save.used,widen32 k] at ee
  have bpe : gpr e 5 = basePtr := by rw [ee]; exact bpd
  have se := p.space.move (Binary.Change.still (lo := 0) (hi := 0) pe.mem)
  obtain ⟨t,pt,et⟩ := at5e8 pe (by rw [bpe]; exact se.stack.read _ _)
  rw [bpe,show basePtr + (-56#64) = totalSlot from rfl,pe.mem,save.total,widen32 small] at et
  refine ⟨t,p.read pt (by rw [et,ee,ed,eq,eb,ea]; rfl)
    (by rw [et,ee,ed,eq,eb,ea]; rfl),⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · rw [et]; rfl
  · rw [et,ee,ed]; rfl
  · rw [et,ee,ed,eq,eb,ea]; exact save.index
  · rw [et,ee,ed,eq]; rfl
  · rw [et,ee,ed,eq,eb]; rfl
  · rw [et,ee,ed,eq,eb,ea]; exact save.offset
  · rw [et,ee,ed,eq,eb,ea]; rfl
  · rw [et,ee]; rfl
  · rw [et,ee,ed,eq,eb,ea]; exact save.pending
  · rw [et,ee,ed,eq,eb,ea]; exact save.length
  · rw [et,ee,ed,eq,eb,ea]; exact ok

omit [DataModel σ] in
theorem successful (h : Site parseCode s 0x5eb) (ok : gpr s 0 = 1)
    (len : gpr s 13 = word n) (size : n < 2^32) :
    ∃ t, Compiled.Cursor parseCode s t 0x5f4 ∧ gpr t 13 = word n ∧ octet t 1 = 1 ∧
      Keep s t [1,13] := by
  obtain ⟨a,pa,ea,fa,za⟩ := at5eb (Compiled.start h)
  obtain ⟨b,pb,eb,fb⟩ := at5ed pa
  obtain ⟨t,pt,et⟩ := at5f0 pb
  have yes : cond a 5 = true := by rw [fa,dword,ok]; rfl
  have no : cond b 4 = false := by rw [fb,za,dword,ok]; rfl
  rw [yes] at eb
  rw [no] at et
  have v : gpr b 13 = word n := by rw [eb,ea]; exact len
  refine ⟨t,pt,?_,?_,?_⟩
  · rw [et]; exact fullword v size
  · rw [octet,et,eb]; exact narrow 1 _
  · intro j free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [et,eb,ea]; simp only [setReg,free.1,free.2,↓reduceIte]

end Parsing

end JobChannel.Controller
