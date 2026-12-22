import Harness.Proofs.Controller.PlanEnd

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

structure Queued (s : X86.State σ) (n turn before idx : Nat) : Prop extends Batch s n turn where
  saved : memLoad s.external savedEnd 32 = word32 before
  small : before < 2^32
  limit : gpr s 13 = 3
  counter : gpr s 15 = word idx
  next : memLoad s.external savedNext 64 = Parsing.field (idx+1) 0
  flag : octet s 14 = 1

variable [Separate σ]

theorem saveNext (p : At img s 0x232 driveSP) (f : Routines img ed)
    (h : Compared s n turn before idx) (lt : idx < n) (buf : Buffer s d) :
    ∃ t, Along img s t 0x23d driveSP ∧ Queued t n turn before idx ∧
      gpr t 7 = Parsing.field idx 0 ∧ Buffer t d := by
  obtain ⟨a,pa,ea⟩ := at232 (p.start f.drive)
  obtain ⟨b,pb,eb⟩ := at235 pa
  have prev := p.read pb (by rw [eb,ea]; rfl)
  have bp : gpr b 5 = mainBP := by rw [eb,ea]; exact h.bp
  have next : gpr b 0 = Parsing.field (idx+1) 0 := by
    have ptr : gpr a 7 = Parsing.field idx 0 := by rw [ea]; exact h.next
    rw [eb,ptr,afterRow]; rfl
  obtain ⟨t,w⟩ := at239 pb.toSite (by rw [bp,nextLoc]; exact prev.last.space.stack.write _ _)
  rw [bp,nextLoc,next] at w
  have path := prev.join (prev.last.spill w)
  have batch := h.toBatch.move path.delta (by rw [w.regs,eb,ea]; rfl) (by rw [w.regs,eb,ea]; rfl)
  refine ⟨t,path,⟨batch,?_,h.small,?_,?_,Parsing.load w (by decide) (by decide),?_⟩,?_,
    (unchanged buf pb.mem).later w.change (by decide) (by decide)⟩
  · rw [lowerLoad w.change,pb.mem,h.saved]
  · rw [w.regs,eb,ea]; exact h.limit
  · rw [w.regs,eb,ea]; exact h.counter
  · rw [octet,w.regs,eb,ea]
    change (((gpr s 0).setWidth 32).setWidth 64).setWidth 8 = _
    rw [keepLow]; exact h.flag.trans (ite_eq_left lt)
  · rw [w.regs,eb,ea]; exact h.next

end Dispatch

end JobChannel.Controller
