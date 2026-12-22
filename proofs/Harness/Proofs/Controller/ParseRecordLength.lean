import Harness.Proofs.Controller.ParseCount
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

structure Complete (s : X86.State σ) (size cnt idx pos n k : Nat) (tag : UInt8) : Prop where
  value : gpr s 0 = tag.toBitVec.setWidth 64
  row : gpr s 1 = word (16*idx)
  offset : gpr s 3 = word pos
  len : gpr s 6 = word n
  size : gpr s 7 = word size
  index : gpr s 14 = word idx
  used : gpr s 12 = word (k+1)
  pending : idx < cnt → (gpr s 15).setWidth 8 = 0

variable [Separate σ]

theorem recordLength (p : Active img s 0x7b8) (f : parseCode.found img)
    (l : IdLocals s cnt calls k n) (args : IdArgs s size cnt idx pos n tag)
    (used : gpr s 12 = word (k+1)) (limit : k < 4096) (small : n < 256) :
    ∃ t, Flow img s t 0x7d5 (names k) ∧ Complete t size cnt idx pos n k tag ∧
      memLoad t.external (idByte k 0) 8 = n.toUInt8.toBitVec ∧
      Binary.Change s t (idByte k 0).toNat ((idByte k 0).toNat+1) := by
  obtain ⟨a,pa,ea⟩ := at7b8 (p.start f) (by rw [p.bp]; exact p.space.stack.read _ _)
  rw [p.bp,show basePtr + (-72#64) = indexSlot from rfl,l.index] at ea
  obtain ⟨b,pb,eb⟩ := at7bc pa
  obtain ⟨c,pc,ec⟩ := at7bf pb
  obtain ⟨d,pd,ed⟩ := at7c3 pc
  obtain ⟨e,pe,ee⟩ := at7c6 pd
  have qe := (((((Quiet.refl s).write ea).write eb).write ec).write ed).write ee
  have prev := p.read (p := names k) pe (qe 4 (by decide)) (qe 5 (by decide))
  obtain ⟨g,pg,eg⟩ := at7cd pe (by rw [prev.atEnd.bp]; exact prev.atEnd.space.stack.read _ _)
  rw [prev.atEnd.bp,pe.mem,show basePtr + (-56#64) = totalSlot from rfl,l.length] at eg
  have src : gpr b 2 = word k := by rw [eb,ea]; rfl
  rw [src,scale64] at ec
  have scaled : gpr c 2 = word (64*k) := by rw [ec]; rfl
  have saved : gpr c 8 = word k := by rw [ec,eb,ea]; rfl
  rw [scaled,saved,scale65] at ed
  have addr : gpr g 8 + (gpr g 2 <<< 0) + 0 = idByte k 0 := by
    rw [eg,ee,ed]; exact addr65 k
  have val : octet g 9 = n.toUInt8.toBitVec := by rw [octet,eg]; exact lowByte small
  have before := p.read (p := names k) pg (by rw [eg]; exact qe 4 (by decide))
    (by rw [eg]; exact qe 5 (by decide))
  obtain ⟨t,w⟩ := at7d1 pg.toSite
    (by rw [addr]; exact (idPort before.atEnd.space limit (by decide)).2)
  rw [addr,val] at w
  have later := keyOrder (i := k+1) (j := 4096) limit
  rw [keyNext] at later
  have base := idNat (off := 0) limit (by decide)
  have delta := Patch.addName (k := k) w.change (by omega) (by omega)
  have after := before.atEnd.changed delta (.single before.atEnd.atPc.rip w.checked)
    w.ready w.rip (by rw [w.regs]) (by rw [w.regs])
  have one : Resident t.external (idByte k 0) [n.toUInt8] := by
    intro i hi
    have zero : i = 0 := by simp at hi; exact hi
    subst i
    rw [bump_zero]; exact w.read
  have length := resident8 one 0 (by simp)
  rw [bump_zero] at length
  refine ⟨t,before.join after,?_,length,(Binary.Change.still pg.mem).then w.change⟩
  constructor <;> rw [w.regs,eg,ee,ed,ec,eb,ea]
  · exact args.value
  · exact args.row
  · exact args.offset
  · exact args.len
  · exact args.size
  · exact args.index
  · exact used
  · exact args.pending

end Parsing

end JobChannel.Controller
