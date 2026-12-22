import Harness.Proofs.Controller.PlanAdvance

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

theorem Queued.move (h : Queued s n turn before idx) (m : Delta s t driveSP.toNat)
    (k : Fixed s t) : Queued t n turn before idx :=
  ⟨h.toBatch.keep m k,(upperLoad m.change).trans h.saved,h.small,
    (k 13 (by decide)).trans h.limit,(k 15 (by decide)).trans h.counter,
    (upperLoad m.change).trans h.next,by rw [octet,k 14 (by decide)]; exact h.flag⟩

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem empty (s : X86.State σ) : Output s true [] :=
  ⟨by decide,fun h => False.elim (by contradiction)⟩

variable [StackModel σ] [Separate σ]

theorem sizeNext (p : At img s 0x23d driveSP) (f : Routines img ed) (r : Constants s ed)
    (q : Queued s n turn before idx) (ptr : gpr s 7 = Parsing.field idx 0)
    (h : Entry s idx pos seen item) (buf : Buffer s d) :
    ∃ t raw, Along img s t 0x249 driveSP ∧ Queued t n turn before idx ∧
      List.length raw = item.reserve ∧ gpr t 0 = success d.length item.reserve ∧
      (d.length + item.reserve ≤ maxRequest → Buffer t (d ++ raw)) := by
  obtain ⟨a,pa,ea⟩ := at23d (p.start f.drive)
  obtain ⟨b,pb,eb⟩ := at242 pa
  rw [BitVec.xor_self] at eb
  have prev := p.read pb (by rw [eb,ea]; rfl)
  have args : gpr b 7 = Parsing.field idx 0 := by rw [eb,ea]; exact ptr
  obtain ⟨t,raw,sz,w⟩ := writeRecord (j := 0x249) prev.last f (r.move prev.delta)
    (invoke244 f.drive) (unchanged buf pb.mem) (h.move prev.delta) args
    (by rw [dword,eb,ea]; rfl) (empty b) (by rw [dword,eb]; rfl)
  have len : raw.length = item.reserve := sz
  have change := w.delta
  rw [prev.last.depth] at change
  have delta := (Delta.still pb.mem).then change
  have keep := (((Fixed.refl s).write ea).write eb).then w.regs
  exact ⟨t,raw,prev.join (prev.last.back w.toBack),q.move delta keep,len,by rw [w.value,len],
    fun fit => w.ok (by rw [len]; exact fit)⟩

end Dispatch

end JobChannel.Controller
