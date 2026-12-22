import Harness.Proofs.Controller.CommandDigits
import Harness.Proofs.Controller.DispatchRow
import Harness.Proofs.Controller.Envelope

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

theorem headerSpace (m : Storage s) : Span s headerAddr 5 := by
  refine ⟨by decide,?_⟩
  intro i lt
  have base : seenAddr.toNat ≤ headerAddr.toNat := by decide
  have top : headerAddr.toNat + 5 ≤ seenAddr.toNat + 0x3450a0 := by decide
  have small : headerAddr.toNat + 5 ≤ 2^64 := by decide
  refine m.write _ _ ?_ ?_ <;> rw [bumpNat (by omega)] <;> omega

variable [Separate σ]

theorem tagAndLength (p : At img s 0x31e driveSP) (f : Routines img ed)
    (tag : octet s 0 = call.tool.tag.toBitVec) (length : gpr s 15 = word call.args.length)
    (small : call.args.length < 2^32) :
    ∃ t, At img t 0x344 driveSP ∧ CheckedTravel s t ∧ Keep s t [0,1,2] ∧
      Binary.Change s t headerAddr.toNat headerEnd ∧ Resident t.external headerAddr call.frame.header := by
  obtain ⟨a,w⟩ := at31e (p.point.site f.drive) (p.space.write _ _)
  rw [tag] at w
  have here := p.point.modified w.change (by decide) w.ready w.rip
  obtain ⟨b,pb,eb⟩ := at324 (Compiled.start (here.site f.drive))
  obtain ⟨c,pc,ec⟩ := at32b pb
  obtain ⟨u,pu,eu⟩ := at32d pc
  have ch : Binary.Change s u headerAddr.toNat sizeAddr.toNat := w.change.then (.still pu.mem)
  have first : Resident u.external headerAddr [call.tool.tag] := by
    rw [pu.mem]; exact one_byte w.read
  have loop : CommandDigits img s 0 u := by
    refine ⟨here.advance pu,?_,?_,?_⟩
    · intro r off
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at off
      rw [eu,ec,eb,w.regs]
      simp only [setReg,off.1,off.2.1,↓reduceIte]
    · rw [eu,ec,BitVec.xor_self]; rfl
    · rw [eu,ec,eb,bump_zero]; rfl
  obtain ⟨t,path,last,kept,delta,sz⟩ := putCommandSize f.drive loop
    (((headerSpace p.space).move ch).part (i := 1) (j := 4) (by decide) (by decide))
  have all : Binary.Change s t headerAddr.toNat headerEnd :=
    (ch.expand (Nat.le_refl _) (by decide)).then (delta.expand (by decide) (Nat.le_refl _))
  rw [dword,length,shrink32 small,natWord32 small] at sz
  have route := ((CheckedTravel.step p.point.rip w.checked).join (.path pu.encoded)).join (.path path)
  exact ⟨t,⟨last,p.space.move all,(kept 4 (by decide)).trans p.depth⟩,route,kept,all,
    (delta.resident first (by rw [List.length_singleton]; decide) (by decide)).append sz⟩

end Dispatch

end JobChannel.Controller
