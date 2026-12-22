import Harness.Proofs.Controller.BadTag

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

theorem missingId (p : Active img s 0x607) (f : parseCode.found img)
    (l : TagAt s size cnt idx pos calls seen tag) (pending : idx < cnt)
    (endAt : pos+1 = size) : BadRow img s := by
  obtain ⟨a,pa,ea,fa⟩ := at607 (p.start f)
  obtain ⟨t,pt,et⟩ := at609 pa
  rw [fa,dword,dword,l.next,l.total,endAt,beq_self_eq_true] at pt
  have path := p.same (p := locals) pt (et.trans ea)
  exact (fail54a path.atEnd f (by rw [octet,et,ea]; exact l.pending pending)).before path

omit [Bindings] in
private theorem outOfRange (small : n < 256) (bad : ¬ JobChannel.fits idMax n) :
    decide (((((word n + -65#64).setWidth 32).setWidth 64).setWidth 8).toNat < 192) = true := by
  change ¬ (0 < n ∧ n ≤ 64) at bad
  rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth,BitVec.toNat_setWidth,
    BitVec.toNat_add,natWord (by omega)]
  have d : (-65#64).toNat = 2^64 - 65 := by decide
  rw [d]; exact decide_eq_true (by omega)

variable [StackModel σ]

theorem badIdRange (p : Active img s 0x61e) (f : parseCode.found img)
    (flag : octet s 15 = 0) (v : gpr s 13 = word n) (small : n < 256)
    (bad : ¬ JobChannel.fits idMax n) : BadRow img s := by
  obtain ⟨a,pa,ea⟩ := at61e (p.start f)
  obtain ⟨b,pb,eb⟩ := at622 pa
  obtain ⟨c,pc,ec,fc⟩ := at625 pb
  obtain ⟨t,pt,et⟩ := at628 pc
  rw [v] at ea
  rw [BitVec.xor_self] at eb
  have out : cond c 2 = true := by rw [fc,octet,eb,ea]; exact outOfRange small bad
  rw [out] at pt
  have path := p.read (p := locals) pt (by rw [et,ec,eb,ea]; rfl) (by rw [et,ec,eb,ea]; rfl)
  exact (fail7f1 path.atEnd f (by rw [octet,et,ec,eb,ea]; exact flag)
    (by rw [octet,et,ec,eb]; rfl)).before path

variable [Separate σ]

theorem shortId (p : Active img s 0x62e) (f : parseCode.found img)
    (l : LengthAt s size cnt idx pos calls seen tag) (pending : idx < cnt)
    (v : gpr s 13 = word n) (no : octet s 8 = 0) (fit : JobChannel.fits idMax n)
    (cur : pos ≤ size) (short : ¬ pos+n ≤ size) (limit : size < 2^32) : BadRow img s := by
  obtain ⟨u,w⟩ := at62e (p.atPc.site f) (by rw [p.bp]; exact p.space.stack.write _ _)
  rw [p.bp] at w
  have first : Flow img s u 0x631 locals := p.spill w
  obtain ⟨a,pa,ea⟩ := at631 (first.atEnd.start f)
  have small : n ≤ 64 := fit.2
  rw [octet,w.regs,v,lowByte (by omega),widenByte (by omega)] at ea
  obtain ⟨b,pb,eb⟩ := at635 pa
  obtain ⟨c,pc,ec⟩ := at637 pb
  obtain ⟨d,pd,ed,fd⟩ := at639 pc
  obtain ⟨e,pe,ee⟩ := at63b pd
  have total : gpr a 7 = word size := by rw [ea]; exact l.total
  have off : gpr a 3 = word pos := by rw [ea]; exact l.offset
  have left := availableBytes total off cur limit eb ec
  have arg : gpr c 6 = word n := by rw [ec,eb,ea]; rfl
  rw [fd,left,subword arg (by omega),natWord32 (by omega),natWord32 (by omega),
    decide_eq_true (by omega)] at pe
  have path := first.extend pe (by rw [ee,ed,ec,eb,ea,w.regs]; rfl) (by rw [ee,ed,ec,eb,ea,w.regs]; rfl)
  exact (fail649 path.atEnd f (by rw [octet,ee,ed,ec,eb,ea]; exact l.pending pending)
    (by rw [octet,ee,ed,ec,eb,ea]; exact no)).before path

end Parsing

end JobChannel.Controller
