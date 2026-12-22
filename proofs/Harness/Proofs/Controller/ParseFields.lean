import Harness.Proofs.Controller.ParseReadLength
import Harness.Proofs.Controller.ParseStores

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

structure BodyFields (s : X86.State σ) (idx pos n : Nat) : Prop where
  offset : memLoad s.external (field idx 8) 32 = word32 pos
  length : memLoad s.external (field idx 12) 32 = word32 n

variable {p : Limit}

theorem BodyFields.keep (b : BodyFields s idx pos n) (patch : Patch s t p)
    (safe : Safe p) (index : idx < 8) (lo : row (idx+1) ≤ p.items) :
    BodyFields t idx pos n := by
  rw [rowNext] at lo
  exact ⟨(patch.fieldKept safe index (by decide) (by omega)).trans b.offset,
    (patch.fieldKept safe index (by decide) (by omega)).trans b.length⟩

theorem readAbove (h : Binary.Change s t lo hi) (after : hi ≤ x.toNat)
    (fit : x.toNat + n/8 ≤ 2^64) : memLoad t.external x n = memLoad s.external x n := by
  apply memLoad_congr
  intro j lt
  unfold memByte
  rw [h.other]
  right
  rw [BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem toBody (l : LengthAt s size cnt idx pos calls seen tag)
    (e : gpr t = setReg (gpr s) 3 ((dword s 3 + 4).setWidth 64))
    (small : pos+4 < 2^32) : LengthAt t size cnt idx (pos+4) calls seen tag := by
  have upd : gpr t 3 = word (pos+4) := by
    rw [e,subword l.offset (by omega)]
    have add : word32 pos + 4 = word32 (pos+4) := (BitVec.ofNat_add ..).symm
    rw [add,widen32 small]; rfl
  refine ⟨⟨?_,?_,?_,?_,?_,upd,?_,?_,?_⟩,?_,?_⟩
  · rw [e]; exact l.total
  · rw [e]; exact l.count
  · rw [e]; exact l.index
  · rw [e]; exact l.items
  · rw [e]; exact l.reply
  · rw [e]; exact l.tally
  · rw [e]; exact l.used
  · rw [e]; exact l.pending
  · rw [e]; exact l.value
  · rw [e]; exact l.row

variable [Separate σ]

theorem writeFields (p : Active img s 0x589) (f : parseCode.found img)
    (l : LengthAt s size cnt idx pos calls seen tag) (index : idx < 8)
    (v : gpr s 13 = word n) (small : n < 2^32) (fit : pos+4 < 2^32) :
    ∃ t, Flow img s t 0x596 (fields idx 8) ∧ LengthAt t size cnt idx (pos+4) calls seen tag ∧
      gpr t 13 = word n ∧ BodyFields t idx (pos+4) n := by
  have addr : gpr s 1 + (gpr s 10 <<< 0) + 12 = field idx 12 := by
    rw [l.row,l.items]; exact rowField idx 12
  obtain ⟨a,wa⟩ := at589 (p.atPc.site f) (by rw [addr]; exact rowPort p.space index (by decide))
  rw [addr,subword v small] at wa
  have first := p.setField wa index
  obtain ⟨b,pb,eb⟩ := at58e (first.atEnd.start f)
  have flow := first.extend pb (by rw [eb]; rfl) (by rw [eb]; rfl)
  have lb := toBody (l.same wa.regs) eb fit
  have addr' : gpr b 1 + (gpr b 10 <<< 0) + 8 = field idx 8 := by
    rw [lb.row,lb.items]; exact rowField idx 8
  obtain ⟨t,wt⟩ := at591 (flow.atEnd.atPc.site f)
    (by rw [addr']; exact rowPort flow.atEnd.space index (by decide))
  rw [addr',subword lb.offset fit] at wt
  have stage : Flow img s b 0x591 (fields idx 8) :=
    flow.expand (by change row idx+8 ≤ row idx+12; omega) (Nat.le_refl _) (fun h => h)
  refine ⟨t,stage.join (flow.atEnd.setField wt index),lb.same wt.regs,?_,
    load wt (by decide) (by decide),?_⟩
  · rw [wt.regs,eb,wa.regs]; exact v
  · have high := rowOrder (i := idx+1) (j := 8) index
    have bound : row 8 ≤ 2^64 := by decide
    rw [rowNext] at high
    rw [readAbove wt.change,pb.mem,load wa (by decide) (by decide)]
    · rw [rowNat index (by decide),rowNat index (by decide)]; omega
    · rw [rowNat index (by decide)]; omega

end Parsing

end JobChannel.Controller
