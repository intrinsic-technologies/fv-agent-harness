import Harness.Proofs.Controller.ParseMatchSize
import Harness.Proofs.Controller.ParseCopySites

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

def copyPC (i n : Nat) := if i = n then 0x7aa else 0x756

structure Writer (img : ByteArray) (origin : X86.State σ)
    (k n i : Nat) (s : X86.State σ) : Prop where
  active : Active img s (copyPC i n)
  stable : Quiet origin s
  slot : gpr s 11 = word (65*k)
  negated : gpr s 10 = -word n
  count : gpr s 6 = word n
  index : gpr s 13 = word (i+1)
  live : i < n → octet s 8 = 1

variable [StackModel σ]

theorem beginCopy (p : Active img s 0x6fe) (f : parseCode.found img)
    (len : gpr s 6 = word n) (l : IdLocals s cnt calls k n)
    (fit : JobChannel.fits Harness.idMax n) :
    ∃ t, Compiled.Cursor parseCode s t 0x756 ∧ Writer img s k n 0 t := by
  obtain ⟨a,pa,ea,fa⟩ := at6fe (p.start f) (by rw [p.bp]; exact p.space.stack.read _ _)
  obtain ⟨b,pb,eb⟩ := at702 pa
  have bound : 0 < n ∧ n ≤ 64 := fit
  have ne : (n.toUInt8.toBitVec == 0) = false := by
    have e := compareSizes (n := n) (k := 0) (by omega) (by decide)
    rw [decide_eq_false (by omega)] at e
    exact e
  rw [fa,p.bp,show basePtr + (-56#64) = totalSlot from rfl,
    firstOctet _ _ l.length (by omega),ne] at pb
  obtain ⟨c,pc,ec⟩ := at708 pb
  obtain ⟨d,pd,ed⟩ := at70b pc
  have bp : gpr d 5 = basePtr := by rw [ed,ec,eb,ea]; exact p.bp
  have space := p.space.move (Binary.Change.still (lo := 0) (hi := 0) pd.mem)
  obtain ⟨e,pe,ee⟩ := at70e pd (by rw [bp]; exact space.stack.read _ _)
  rw [bp,pd.mem,show basePtr + (-72#64) = indexSlot from rfl,l.index] at ee
  obtain ⟨g,pg,eg⟩ := at712 pe
  obtain ⟨j,pj,ej⟩ := at715 pg
  obtain ⟨m,pm,em⟩ := at719 pj
  obtain ⟨q,pq,eq⟩ := at71c pm
  obtain ⟨r,pr,er⟩ := at71f pq
  obtain ⟨t,pt,et⟩ := at725 pr
  have qd := ((((Quiet.refl s).same ea).same eb).write ec).write ed
  have qm := (((qd.write ee).write eg).write ej).write em
  have qt := ((qm.write eq).write er).same et
  have off : gpr g 11 = word k := by rw [eg,ee]; rfl
  rw [off,scale64] at ej
  have offset : gpr j 11 = word (64*k) := by rw [ej]; rfl
  have key : gpr j 2 = word k := by rw [ej,eg,ee]; rfl
  rw [offset,key,scale65] at em
  have index : gpr c 10 = word n := by rw [ec,eb,ea]; exact len
  have act := (p.read (p := locals) pt (qt 4 (by decide)) (qt 5 (by decide))).atEnd
  refine ⟨t,pt,?_,qt,?_,?_,(qt 6 (by decide)).trans len,?_,?_⟩
  · rw [copyPC,ite_eq_right (by omega)]; exact act
  · rw [et,er,eq,em]; rfl
  · rw [et,er,eq,em,ej,eg,ee,ed,index]; rfl
  · rw [et,er]; rfl
  · intro _; rw [octet,et,er,eq]; exact narrow 1 _

end Parsing

end JobChannel.Controller
