import Harness.Proofs.Controller.CommandOffer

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
  {batch todo xs : List Harness.Item} {records : List Harness.Record}
  {k1 k2 : List Bytes} {rc : Word}

open Writing
variable {pipe : Harness.Pipe} {signals : List Signal} {stop mid : Stop σ}
  {entryPc returnPc' : Nat} {stream : Bytes} {outcome : Harness.Transfer}
  {caller copy other : X86.State σ}

open Parsing

structure Resumed (img : ByteArray) (s t : X86.State σ) (j : Nat) (v : Word) : Prop where
  point : At img t j driveSP
  scratch : Scratch s t
  kept : Fixed s t
  offset : memLoad t.external savedNext 64 = memLoad s.external savedNext 64
  rc : gpr t 0 = v

theorem Resumed.index (r : Resumed img s t j v) (q : Index s n turn idx) : Index t n turn idx :=
  r.scratch.fixed q r.kept

theorem Resumed.command (r : Resumed img s t j v) (h : CommandAt s idx pos seen call) :
    CommandAt t idx pos seen call := h.move r.scratch r.kept r.offset

variable [Separate σ]

theorem Offer.resume (h : Offer img s caller a i j pipe x data)
    (e : Session a pipe x a [] data signals stop) (ret : CoreTransfer.Returned a stop.state v)
    (io : pipe.writes = false → resultAddr.toNat ≤ x.toNat ∧ x.toNat + data.length ≤ headerEnd) :
    Resumed img caller stop.state j v := by
  have sp := h.atCall.depth
  have m := scratchCall h.atCall h.inv e io
  have back := h.inv.back (lo := resultAddr.toNat) e ret (by decide) (by rw [sp]; decide)
    (fun read => ⟨(io read).1, Nat.le_trans (io read).2 (by rw [sp]; decide)⟩)
  exact ⟨⟨back.point.toPlaced,h.atCall.space.move m.change,back.sp.trans sp⟩,
    m,back.saved,upperLoad back.delta (by rw [sp]; decide),back.result⟩

theorem Offer.afterWrite (h : Offer img s caller a i j .command x data)
    (e : Session a .command x a [] data signals stop) (ret : CoreTransfer.Returned a stop.state v) :
    Resumed img caller stop.state j v := h.resume e ret (by intro bad; contradiction)

omit [Separate σ] in
theorem afterHeader (p : At img s 0x35a driveSP) (f : Program img ed)
    (err : Bool) (ret : gpr s 0 = if err then 2 else 0) :
    ∃ t, At img t (if err then 0x38a else 0x36a) driveSP ∧ CheckedTravel s t ∧
      t.external = s.external ∧ Fixed s t ∧ gpr t 0 = 2 ∧ gpr t 2 = 2 := by
  obtain ⟨a,pa,ea⟩ := at35a (p.start f.writers.drive)
  obtain ⟨b,pb,eb⟩ := at35c pa
  obtain ⟨c,pc,ec⟩ := at361 pb
  obtain ⟨d,pd,ed,fd⟩ := at366 pc
  obtain ⟨t,pt,et⟩ := at368 pd
  have branch : cond d 5 = err := by
    rw [fd,dword,ec,eb,ea]
    change (!(((dword s 0).setWidth 64).setWidth 32 == 0)) = err
    rw [dword,ret]; cases err <;> decide
  rw [branch] at pt
  have path := p.read pt (by rw [et,ed,ec,eb,ea]; rfl)
  exact ⟨t,path.last,path.route,pt.mem,
    (((((Fixed.refl s).write ea).write eb).write ec).same ed).same et,
    by rw [et,ed,ec]; rfl,by rw [et,ed,ec,eb]; rfl⟩

end Dispatch

end JobChannel.Controller
