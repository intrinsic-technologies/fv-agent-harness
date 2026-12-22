import Harness.Proofs.Controller.PlanJoin
import Harness.Proofs.Controller.PlanFitSites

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

namespace Dispatch
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v sp fp : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {ed : Edition} {level off len count tag slot yes no : Nat}
  {tail body token pre left right : Bytes} {mode : Bool} {ch : UInt8}
  {item : Harness.Item} {items : List Harness.Item} {call : Harness.Call}
  {keys : List Bytes} {cfg : Harness.Config}
variable {idx seen size : Nat} {tool : Harness.Tool} {out gap : Bytes}
variable {cnt turn before current num : Nat} {args extra prior history : Bytes}
  {batch todo xs : List Harness.Item} {records : List Harness.Record} {entry : Harness.Record}
  {k1 k2 : List Bytes} {rc : Word}

open Writing

def suffixPC (n : Nat) : Nat := if n + suffixLength ≤ maxRequest then 0x2a4 else 0x70

omit [Bindings] in
theorem suffixCompare (ok : n ≤ maxRequest) :
    (word n + (-0x1ff8b9#64)).toNat < 0x748 ↔ ¬ n + suffixLength ≤ maxRequest := by
  have offset : (-0x1ff8b9#64).toNat = 2^64 - 0x1ff8b9 := by decide
  rw [BitVec.toNat_add,offset,natWord (Nat.lt_of_le_of_lt ok (by decide))]
  unfold maxRequest at ok ⊢
  unfold suffixLength
  omega

theorem testSuffix (p : At img s 0x28c driveSP) (f : Routines img ed) (buf : Buffer s d) :
    ∃ t, Compiled.Cursor dispatchCode s t (suffixPC d.length) ∧ Fixed s t ∧ gpr t 4 = gpr s 4 := by
  obtain ⟨a,pa,ea⟩ := at28c (p.start f.drive) buf.read
  rw [buf.used,widen32 (bufferSmall buf.size)] at ea
  obtain ⟨b,pb,eb⟩ := at292 pa
  obtain ⟨c,pc,ec,fc⟩ := at298 pb
  obtain ⟨t,pt,et⟩ := at29e pc
  have result : gpr b 0 = word d.length + (-0x1ff8b9#64) := by rw [eb,ea]; rfl
  rw [fc,result] at pt
  have k := ((((Fixed.refl s).write ea).write eb).same ec).same et
  refine ⟨t,?_,k,by rw [et,ec,eb,ea]; rfl⟩
  unfold suffixPC
  by_cases fit : d.length + suffixLength ≤ maxRequest
  · have ok := mt (suffixCompare buf.size).mp (not_not_intro fit)
    rw [ite_eq_left fit]; rw [decide_eq_false ok] at pt; exact pt
  · rw [ite_eq_right fit]; rw [decide_eq_true ((suffixCompare buf.size).mpr fit)] at pt; exact pt

variable [Separate σ]

theorem rewind (p : At img s 0x2a4 driveSP) (f : Routines img ed)
    (buf : Buffer s (d ++ raw)) (size : gpr s 15 = word d.length) :
    ∃ t, Along img s t 0x2ab driveSP ∧ gpr t = gpr s ∧ Buffer t d := by
  obtain ⟨t,w⟩ := at2a4 (p.point.site f.drive) buf.write
  have len := buf.size
  rw [List.length_append] at len
  have fit : d.length ≤ maxRequest := by omega
  rw [dword,size,shrink32 (bufferSmall fit)] at w
  have ch := w.change
  have m : Delta s t (upper driveSP) := by
    refine ⟨ch.expand (Nat.le_refl _) (by decide),fun x lo _ => ch.other x (.inr ?_)⟩
    exact Nat.le_trans (by decide) lo
  exact ⟨t,p.stored m w.ready w.rip w.regs w.checked,w.regs,fit,
    ch.higher buf.bytes.head (by decide) (Nat.le_trans (Nat.add_le_add_left fit _) buf.room.bound),
    Parsing.load w (by decide) (by decide),ch.read buf.read,ch.write buf.write,buf.room.move ch⟩

end Dispatch

end JobChannel.Controller
