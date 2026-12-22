import Harness.Proofs.Controller.BadIdHeader
import Harness.Proofs.Controller.BadSameSites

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

theorem lastPair (h : Site parseCode s 0x6cb) (r : Comparing s d d i)
    (last : i+1 = d.length) (fit : d.length < 2^32) :
    ∃ t, Compiled.Cursor parseCode s t 0x6d7 ∧ Minor s t := by
  obtain ⟨a,pa,ea⟩ := at6cb (Compiled.start h)
  obtain ⟨b,pb,eb,fb⟩ := at6ce pa
  obtain ⟨c,pc,ec⟩ := at6d1 pb
  have k : gpr a 2 = word d.length := by rw [ea,r.pos,successor,last]; rfl
  have size : gpr a 6 = word d.length := by rw [ea]; exact r.len
  rw [fb,k,size,beq_self_eq_true] at pc
  obtain ⟨e,pe,ee⟩ := at6d3 pc
  have len : gpr c 6 = word d.length := by rw [ec,eb,size]
  rw [fullword len fit] at ee
  obtain ⟨g,pg,eg⟩ := at6d5 pe
  obtain ⟨j,pj,ej,fj⟩ := at684 pg
  obtain ⟨t,pt,et⟩ := at686 pj
  have equal : cond j 4 = true := by
    rw [fj,dword,dword,eg,ee]
    change (BitVec.setWidth 32 (word d.length) == (gpr c 6).setWidth 32) = true
    rw [len,beq_self_eq_true]
  rw [equal] at pt
  have keep := (((Minor.refl s).write ea).same eb).same ec
  exact ⟨t,pt,(((keep.write ee).same eg).same ej).same et⟩

theorem equalPairs {s : X86.State σ} {i : Nat}
    (h : Site parseCode s 0x6c0) (r : Comparing s d d i)
    (lt : i < d.length) (fit : d.length < 2^32) :
    ∃ t, Compiled.Cursor parseCode s t 0x6d7 ∧ Minor s t := by
  obtain ⟨a,pa,ma,k⟩ := compareBytes h r lt lt
  rw [ite_eq_left rfl] at pa
  have after := r.next pa.mem ma k
  by_cases last : i+1 = d.length
  · obtain ⟨t,pt,mt⟩ := lastPair pa.toSite after last fit
    exact ⟨t,pa.join pt,ma.then mt⟩
  obtain ⟨b,pb,mb,rb⟩ := nextPair pa.toSite after (by omega) (by omega)
  obtain ⟨t,pt,mt⟩ := equalPairs pb.toSite rb (by omega) fit
  exact ⟨t,(pa.join pb).join pt,(ma.then mb).then mt⟩
termination_by d.length-i
decreasing_by omega

theorem equalEntry (p : Active img s 0x699) (f : parseCode.found img)
    (src : ByteSource s (gpr s 9) d) (fit : JobChannel.fits idMax d.length)
    (prev : KeyAt s k d) (off : gpr s 10 = idByte k 1) (slot : gpr s 11 = word k)
    (len : memLoad s.external totalSlot 64 = word d.length)
    (count : gpr s 6 = word d.length) :
    ∃ t, Compiled.Cursor parseCode s t 0x6d7 ∧ Minor s t := by
  have small : 0 < d.length ∧ d.length ≤ 64 := fit
  obtain ⟨a,pa,ma⟩ := compareSize p f prev slot len (by omega)
  rw [ite_eq_left rfl] at pa
  have fp := (ma 5 (by decide)).trans p.bp
  have sp := p.space.move (Binary.Change.still (lo := 0) (hi := 0) pa.mem)
  obtain ⟨b,pb,mb,z⟩ := equalSize pa.toSite sp fp (n := d.length) (by rw [pa.mem,len]) fit
  have q := ma.then mb
  have c : Comparing b d d 0 := by
    refine ⟨?_,?_,(q 6 (by decide)).trans count,z⟩
    · rw [q 9 (by decide)]; exact UTF8.sameBytes src (pb.mem.trans pa.mem)
    · rw [q 10 (by decide),off]
      exact UTF8.sameBytes (prev.source p.space) (pb.mem.trans pa.mem)
  obtain ⟨t,pt,mt⟩ := equalPairs pb.toSite c small.1 (by omega)
  exact ⟨t,(pa.join pb).join pt,q.then mt⟩

end Parsing

end JobChannel.Controller
