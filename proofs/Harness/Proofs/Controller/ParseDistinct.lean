import Harness.Proofs.Controller.ParseScanEntry
import Harness.Proofs.Controller.ParseScanNext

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

theorem Known.same (r : Known s keys) (e : t.external = s.external) : Known t keys :=
  r.keep (Patch.still (p := locals) e) localSafe rfl (keyOrder r.fit)

theorem scanRemaining {s : X86.State σ} {i : Nat}
    (p : Active img s 0x699) (f : parseCode.found img) (table : Known s keys)
    (src : ByteSource s (gpr s 9) d) (fit : JobChannel.fits Harness.idMax d.length)
    (fresh : d ∉ keys) (l : IdLocals s cnt calls keys.length d.length)
    (len : gpr s 6 = word d.length) (lt : i < keys.length)
    (ptr : gpr s 10 = idByte i 1) (idx : gpr s 11 = word i) :
    ∃ t, Compiled.Cursor parseCode s t 0x6fe ∧ Quiet s t := by
  have ne : d ≠ keys[i] := by
    intro eq
    apply fresh
    rw [eq]
    exact List.getElem_mem _
  obtain ⟨a,pa,ma⟩ := scanEntry p f src fit (table.table i lt) ptr idx l.length len ne
  have space := p.space.move (Binary.Change.still (lo := 0) (hi := 0) pa.mem)
  obtain ⟨b,pb,qb,addr,index,_⟩ := nextKey pa.toSite ((ma 5 (by decide)).trans p.bp)
    space (seen := keys.length) (by rw [pa.mem,l.index])
    ((ma 10 (by decide)).trans ptr) ((ma 11 (by decide)).trans idx) lt table.fit
  have q := ma.quiet.then qb
  by_cases last : i+1 = keys.length
  · rw [ite_eq_left last] at pb
    exact ⟨b,pa.join pb,q⟩
  rw [ite_eq_right last] at pb
  have active := (p.read (p := locals) (pa.join pb) (q 4 (by decide)) (q 5 (by decide))).atEnd
  have same := pb.mem.trans pa.mem
  have bytes : ByteSource b (gpr b 9) d := by
    rw [q 9 (by decide)]; exact UTF8.sameBytes src same
  obtain ⟨t,pt,qt⟩ := scanRemaining active f (table.same same) bytes fit fresh (l.same same)
    ((q 6 (by decide)).trans len) (i := i+1) (by omega) addr index
  exact ⟨t,(pa.join pb).join pt,q.then qt⟩
termination_by keys.length-i
decreasing_by omega

variable [StackModel σ]

theorem distinctId (p : Active img s 0x66a) (f : parseCode.found img) (table : Known s keys)
    (src : ByteSource s (gpr s 9) d) (fit : JobChannel.fits Harness.idMax d.length)
    (fresh : d ∉ keys) (l : IdLocals s cnt calls keys.length d.length)
    (len : gpr s 6 = word d.length) (k : gpr s 12 = word keys.length) :
    ∃ t, Compiled.Cursor parseCode s t 0x6fe ∧ Quiet s t := by
  obtain ⟨a,pa,q,has⟩ := startScan (p.atPc.site f) k table.fit
  by_cases empty : keys.length = 0
  · rw [ite_eq_left empty] at pa
    exact ⟨a,pa,q⟩
  rw [ite_eq_right empty] at pa
  have active := (p.read (p := locals) pa (q 4 (by decide)) (q 5 (by decide))).atEnd
  have bytes : ByteSource a (gpr a 9) d := by
    rw [q 9 (by decide)]; exact UTF8.sameBytes src pa.mem
  obtain ⟨t,pt,qt⟩ := scanRemaining active f (table.same pa.mem) bytes fit fresh (l.same pa.mem)
    ((q 6 (by decide)).trans len) (Nat.pos_of_ne_zero empty) (has empty).1 (has empty).2.1
  exact ⟨t,pa.join pt,q.then qt⟩

end Parsing

end JobChannel.Controller
