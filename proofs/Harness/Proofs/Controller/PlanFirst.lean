import Harness.Proofs.Controller.PlanLoop
import Harness.Proofs.Controller.PlanBeginSites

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

structure First (s : X86.State σ) (n turn before : Nat) : Prop extends Batch s n turn where
  saved : gpr s 15 = word before
  flag : memLoad s.external savedNext 8 = 1

theorem First.move (h : First s n turn before) (m : Delta s t driveSP.toNat)
    (k : Fixed s t) : First t n turn before :=
  ⟨h.toBatch.keep m k,(k 15 (by decide)).trans h.saved,(upperLoad m.change).trans h.flag⟩

theorem firstLimit (p : At img s 0x26f driveSP) (f : Routines img ed)
    (h : First s n turn before) (limit : gpr s 13 = 3) :
    ∃ t, Along img s t 0x1b9 driveSP ∧ Batch t n turn ∧ gpr t 13 = 3 := by
  obtain ⟨a,pa,ea⟩ := at26f (p.start f.drive)
    (by rw [h.bp,nextLoc]; exact p.space.stack.read _ _)
  rw [h.bp,nextLoc,h.flag] at ea
  obtain ⟨b,pb,eb,fb⟩ := at273 pa
  obtain ⟨t,pt,et⟩ := at275 pb
  have bit : octet a 0 = 1 := by rw [octet,ea]; rfl
  rw [fb,bit] at pt
  have prev := p.read pt (by rw [et,eb,ea]; rfl)
  have keep := (((Fixed.refl s).write ea).same eb).same et
  exact ⟨t,prev,h.toBatch.keep prev.delta keep,(keep 13 (by decide)).trans limit⟩

variable [Separate σ]

theorem beginSizing (p : At img s 0x1df driveSP) (f : Routines img ed)
    (h : Batch s n turn) (rows : gpr s 14 = itemsAddr)
    (len : gpr s 15 = word d.length) (buf : Buffer s d) :
    ∃ t, Along img s t 0x1ee driveSP ∧ First t n turn d.length ∧
      gpr t 14 = Parsing.field 0 0 ∧ Buffer t d := by
  obtain ⟨a,pa,ea,fa⟩ := at1df (p.start f.drive) (p.space.read _ _)
  rw [h.nz] at fa
  obtain ⟨b,pb,eb,fb⟩ := at1e6 pa
  obtain ⟨c,pc,ec⟩ := at1e9 pb
  rw [fb,cmpNotEqual,fa] at pc
  rw [fa] at eb
  have prev := p.read pc (by rw [ec,eb,ea]; rfl)
  have fixed := (((Fixed.refl s).same ea).write eb).same ec
  have bp := fixed.bp.trans h.bp
  have bit : octet c 0 = 1 := by rw [octet,ec,eb]; exact narrow 1 _
  obtain ⟨t,w⟩ := at1eb pc.toSite (by rw [bp,nextLoc]; exact prev.last.space.stack.write _ _)
  rw [bp,nextLoc,bit] at w
  have path := prev.join (prev.last.byte w)
  have keep := fixed.same w.regs
  refine ⟨t,path,⟨h.keep path.delta keep,(keep 15 (by decide)).trans len,?_⟩,
    (keep 14 (by decide)).trans rows,(unchanged buf pc.mem).later w.change (by decide) (by decide)⟩
  rw [w.mem]
  exact memLoad_memStore_of_accessible _ _ (by decide) (by decide) _ w.access.mem w.access.low

end Dispatch

end JobChannel.Controller
