import Harness.Proofs.Controller.BadEqual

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

theorem duplicateExit (p : Active img s 0x6d7) (f : parseCode.found img)
    (live : octet s 13 = 1) (flag : octet s 15 = 0) : BadRow img s := by
  obtain ⟨a,pa,ea,fa⟩ := at6d7 (p.start f)
  obtain ⟨b,pb,eb⟩ := at6db pa
  have next : cond a 4 = false := by rw [fa,live]; rfl
  rw [next] at pb
  obtain ⟨c,pc,ec⟩ := at6dd pb
  rw [BitVec.xor_self] at ec
  have keep := (((Quiet.refl s).same ea).same eb).write ec
  have base := (keep 5 (by decide)).trans p.bp
  have space := p.space.move (Binary.Change.still (lo := 0) (hi := 0) pc.mem)
  obtain ⟨d,pd,ed⟩ := at6e0 pc (by rw [base]; exact space.stack.read _ _)
  obtain ⟨e,pe,ee⟩ := at6e4 pd
  obtain ⟨g,pg,eg⟩ := at6eb pe
  have bp : gpr g 5 = basePtr := by rw [eg,ee,ed]; exact base
  have m := p.space.move (Binary.Change.still (lo := 0) (hi := 0) pg.mem)
  obtain ⟨h,ph,eh⟩ := at6f2 pg (by rw [bp]; exact m.stack.read _ _)
  have m' := p.space.move (Binary.Change.still (lo := 0) (hi := 0) ph.mem)
  have bp' : gpr h 5 = basePtr := by rw [eh]; exact bp
  obtain ⟨j,pj,ej⟩ := at6f5 ph (by rw [bp']; exact m'.stack.read _ _)
  obtain ⟨t,pt,et⟩ := at6f9 pj
  have path := p.read (p := locals) pt
    (by rw [et,ej,eh,eg,ee,ed]; exact keep 4 (by decide))
    (by rw [et,ej,eh,eg,ee,ed]; exact keep 5 (by decide))
  have no : octet t 8 = 0 := by rw [octet,et,ej,eh,eg,ee,ed,ec]; rfl
  have bad : octet t 15 = 0 := by rw [octet,et,ej,eh,eg,ee,ed,ec,eb,ea]; exact flag
  exact (fail7f1 path.atEnd f bad no).before path

theorem duplicateRemaining {s : X86.State σ} {i : Nat}
    (p : Active img s 0x699) (f : parseCode.found img) (table : Known s keys)
    (src : ByteSource s (gpr s 9) d) (fit : JobChannel.fits idMax d.length)
    (hit : j < keys.length) (dup : d = keys[j]) (before : i ≤ j)
    (l : IdLocals s cnt calls keys.length d.length)
    (len : gpr s 6 = word d.length) (ptr : gpr s 10 = idByte i 1) (idx : gpr s 11 = word i)
    (live : octet s 13 = 1) (flag : octet s 15 = 0) : BadRow img s := by
  have lt : i < keys.length := by omega
  by_cases eq : d = keys[i]
  · have old : KeyAt s i d := by rw [eq]; exact table.table i lt
    obtain ⟨t,pt,mt⟩ := equalEntry p f src fit old ptr idx l.length len
    have flow := p.read (p := locals) pt (mt 4 (by decide)) (mt 5 (by decide))
    exact (duplicateExit flow.atEnd f (by rw [octet,mt 13 (by decide)]; exact live)
      (by rw [octet,mt 15 (by decide)]; exact flag)).before flow
  have later : i < j := Nat.lt_of_le_of_ne before (by intro e; subst j; exact eq dup)
  obtain ⟨a,pa,ma⟩ := scanEntry p f src fit (table.table i lt) ptr idx l.length len eq
  have space := p.space.move (Binary.Change.still (lo := 0) (hi := 0) pa.mem)
  obtain ⟨b,pb,qb,addr,index,more⟩ := nextKey pa.toSite ((ma 5 (by decide)).trans p.bp)
    space (seen := keys.length) (by rw [pa.mem,l.index])
    ((ma 10 (by decide)).trans ptr) ((ma 11 (by decide)).trans idx) lt table.fit
  have q := ma.quiet.then qb
  rw [ite_eq_right (by omega)] at pb
  have flow := p.read (p := locals) (pa.join pb) (q 4 (by decide)) (q 5 (by decide))
  have same := pb.mem.trans pa.mem
  have bytes : ByteSource b (gpr b 9) d := by
    rw [q 9 (by decide)]; exact UTF8.sameBytes src same
  exact (duplicateRemaining flow.atEnd f (table.same same) bytes fit hit dup
    (i := i+1) later (l.same same) ((q 6 (by decide)).trans len) addr index
    (more (by omega)) (by rw [octet,q 15 (by decide)]; exact flag)).before flow
termination_by j-i
decreasing_by omega

theorem duplicateId (p : Active img s 0x66a) (f : parseCode.found img) (table : Known s keys)
    (src : ByteSource s (gpr s 9) d) (fit : JobChannel.fits idMax d.length)
    (dup : d ∈ keys) (l : IdLocals s cnt calls keys.length d.length)
    (len : gpr s 6 = word d.length) (k : gpr s 12 = word keys.length)
    (flag : octet s 15 = 0) : BadRow img s := by
  obtain ⟨j,hit,eq⟩ := List.getElem_of_mem dup
  obtain ⟨a,pa,q,has⟩ := startScan (p.atPc.site f) k table.fit
  have more : keys.length ≠ 0 := by omega
  rw [ite_eq_right more] at pa
  have flow := p.read (p := locals) pa (q 4 (by decide)) (q 5 (by decide))
  have bytes : ByteSource a (gpr a 9) d := by
    rw [q 9 (by decide)]; exact UTF8.sameBytes src pa.mem
  obtain ⟨ptr,index,live⟩ := has more
  exact (duplicateRemaining flow.atEnd f (table.same pa.mem) bytes fit hit eq.symm (Nat.zero_le _)
    (l.same pa.mem) ((q 6 (by decide)).trans len) ptr index live
    (by rw [octet,q 15 (by decide)]; exact flag)).before flow

end Parsing

end JobChannel.Controller
