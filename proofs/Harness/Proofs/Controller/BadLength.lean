import Harness.Proofs.Controller.BadBranch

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

theorem shortLength (p : Active img s 0x57a) (f : parseCode.found img)
    (l : LengthAt s size cnt idx pos calls seen tag) (pending : idx < cnt)
    (left : pos ≤ size) (short : size < pos + 4) (small : size < 2^32) : BadRow img s := by
  obtain ⟨a,pa,ea⟩ := at57a (p.start f)
  obtain ⟨b,pb,eb⟩ := at57c pa
  obtain ⟨c,pc,ec,fc⟩ := at57e pb
  obtain ⟨t,pt,et⟩ := at581 pc
  have e := availableBytes l.total l.offset left small ea eb
  rw [fc,e,natWord32 (by omega),decide_eq_true (by omega)] at pt
  have path := p.read (p := locals) pt (by rw [et,ec,eb,ea]; rfl) (by rw [et,ec,eb,ea]; rfl)
  exact (fail524 path.atEnd f (by rw [octet,et,ec,eb,ea]; exact l.pending pending)).before path

theorem invalidLength (p : Active img s 0x596) (f : parseCode.found img)
    (l : LengthAt s size cnt idx pos calls seen tag) (pending : idx < cnt)
    (v : gpr s 13 = word n) (bound : n < 2^32)
    (fit : pos ≤ size) (bad : ¬ (0 < n ∧ pos+n ≤ size)) (small : size < 2^32) :
    BadRow img s := by
  obtain ⟨a,pa,ea⟩ := at596 (p.start f)
  obtain ⟨b,pb,eb⟩ := at598 pa
  obtain ⟨c,pc,ec⟩ := at59a pb
  obtain ⟨d,pd,ed,fd⟩ := at59e pc
  obtain ⟨t,pt,et⟩ := at5a0 pd
  have ax : gpr a 1 = word size := by rw [ea,fullword l.total small]; rfl
  have bx : gpr a 3 = word pos := by rw [ea]; exact l.offset
  have left : dword c 1 = word32 (size-pos) := by
    rw [dword,ec,eb,subword ax small,subword bx (by omega),UTF8.lower (by omega) (by omega)]
    change ((word32 (size-pos)).setWidth 64).setWidth 32 = _
    rw [widen32 (by omega),shrink32 (by omega)]
  have len : gpr b 13 = word n := by rw [eb,ea]; exact v
  have no : ¬ ((dword c 2).toNat < (dword c 1).toNat) := by
    rw [left,natWord32 (by omega)]
    by_cases positive : 0 < n
    · have minus : word n + -1#64 = word (n-1) := by
        rw [BitVec.add_neg_eq_sub]
        exact BitVec.ofNat_sub_ofNat_of_le n 1 (by decide) positive
      have check : dword c 2 = word32 (n-1) := by
        rw [dword,ec,len,minus,shrink32 (by omega),widen32 (by omega)]
        exact shrink32 (by omega)
      rw [check,natWord32 (by omega)]
      omega
    have zero : n = 0 := by omega
    rw [dword,ec,len,zero]
    change ¬ (4294967295 < size - pos)
    omega
  rw [fd,decide_eq_false no] at pt
  have path := p.read (p := locals) pt (by rw [et,ed,ec,eb,ea]; rfl) (by rw [et,ed,ec,eb,ea]; rfl)
  exact (fail524 path.atEnd f (by rw [octet,et,ed,ec,eb,ea]; exact l.pending pending)).before path

theorem overCap (p : Active img s 0x5a2) (f : parseCode.found img)
    (flag : octet s 15 = 0) (x : gpr s 0 = tag.toBitVec.setWidth 64)
    (v : gpr s 13 = word n) (small : n < 2^32)
    (arg : tag ≠ 7) (bad : ¬ n ≤ Harness.argsMax) : BadRow img s := by
  obtain ⟨a,pa,ea,fa⟩ := at5a2 (p.start f)
  obtain ⟨b,pb,eb⟩ := at5a4 pa
  rw [fa,octet,x,octet_wide,validTag,decide_eq_false arg] at pb
  obtain ⟨c,pc,ec,fc⟩ := at5a6 pb
  obtain ⟨t,pt,et⟩ := at5ad pc
  have e : gpr b 13 = word n := by rw [eb,ea]; exact v
  change ¬ n ≤ 65536 at bad
  rw [fc,subword e small,natWord32 small,decide_eq_false bad] at pt
  have path := p.same (p := locals) pt (et.trans (ec.trans (eb.trans ea)))
  exact (fail524 path.atEnd f (by rw [octet,et,ec,eb,ea]; exact flag)).before path

end Parsing

end JobChannel.Controller
