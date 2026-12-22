import Harness.Proofs.Controller.ParseMismatch
import Harness.Proofs.Controller.ParseMatchSize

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

theorem equalSize (pc : Site parseCode s 0x6b4) (storage : Storage s)
    (fp : gpr s 5 = basePtr) (len : memLoad s.external totalSlot 64 = word n)
    (ok : JobChannel.fits Harness.idMax n) :
    ∃ t, Compiled.Cursor parseCode s t 0x6c0 ∧ Minor s t ∧ gpr t 2 = word 0 := by
  obtain ⟨a,pa,ea,fa⟩ := at6b4 (Compiled.start pc) (by rw [fp]; exact storage.stack.read _ _)
  obtain ⟨b,pb,eb⟩ := at6b8 pa
  have size : 0 < n ∧ n ≤ 64 := ok
  have ne : (n.toUInt8.toBitVec == 0) = false := by
    have e := compareSizes (n := n) (k := 0) (by omega) (by decide)
    rw [decide_eq_false (by omega)] at e
    exact e
  rw [fa,fp,show basePtr + (-56#64) = totalSlot from rfl,
    firstOctet _ _ len (by omega),ne] at pb
  obtain ⟨c,pc,ec⟩ := at6ba pb
  obtain ⟨t,pt,et⟩ := at6bc pc
  refine ⟨t,pt,((((Minor.refl s).same ea).same eb).write ec).same et,?_⟩
  rw [et,ec,BitVec.xor_self]; rfl

theorem scanEntry (p : Active img s 0x699) (f : parseCode.found img)
    (src : ByteSource s (gpr s 9) d) (fit : JobChannel.fits Harness.idMax d.length)
    (prev : KeyAt s k raw) (off : gpr s 10 = idByte k 1) (slot : gpr s 11 = word k)
    (len : memLoad s.external totalSlot 64 = word d.length)
    (count : gpr s 6 = word d.length) (diff : d ≠ raw) :
    ∃ t, Compiled.Cursor parseCode s t 0x688 ∧ Minor s t := by
  have small : 0 < d.length ∧ d.length ≤ 64 := fit
  obtain ⟨a,pa,ma⟩ := compareSize p f prev slot len (by omega)
  by_cases eq : raw.length = d.length
  · rw [ite_eq_left eq] at pa
    have fp := (ma 5 (by decide)).trans p.bp
    have sp := p.space.move (Binary.Change.still (lo := 0) (hi := 0) pa.mem)
    obtain ⟨b,pb,mb,z⟩ := equalSize pa.toSite sp fp (n := d.length) (by rw [pa.mem,len]) fit
    have q := ma.then mb
    have c : Comparing b d raw 0 := by
      refine ⟨?_,?_,(q 6 (by decide)).trans count,z⟩
      · rw [q 9 (by decide)]; exact UTF8.sameBytes src (pb.mem.trans pa.mem)
      · rw [q 10 (by decide),off]
        exact UTF8.sameBytes (prev.source p.space) (pb.mem.trans pa.mem)
    obtain ⟨g,pg,mg,j,lt,k⟩ := mismatch pb.toSite c small.1 (by omega)
      eq.symm diff (fun _ h => (Nat.not_lt_zero _ h).elim)
    obtain ⟨t,pt,et⟩ := different pg.toSite ((mg 6 (by decide)).trans c.len) k lt (by omega)
    exact ⟨t,((pa.join pb).join pg).join pt,(q.then mg).same et⟩
  · rw [ite_eq_right eq] at pa
    exact ⟨a,pa,ma⟩

end Parsing

end JobChannel.Controller
