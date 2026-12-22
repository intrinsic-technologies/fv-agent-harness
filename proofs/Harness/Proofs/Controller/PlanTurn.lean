import Harness.Proofs.Controller.PlanCapacity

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

def turnPC (turn : Nat) := if turn < 5 then 0x70 else 0x1df

theorem testTurn (p : At img s 0x1d6 driveSP) (f : Driver img ed)
    (h : Batch s n turn) (bound : turn < 2^32) :
    ∃ t, Compiled.Cursor dispatchCode s t (turnPC turn) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ea,fa⟩ := at1d6 (p.start f.writers.drive)
  obtain ⟨t,pt,et⟩ := at1d9 pa
  rw [fa,dword,h.round,shrink32 bound,natWord32 bound] at pt
  simp only [decide_eq_true_eq] at pt
  exact ⟨t,pt,et.trans ea⟩

variable [StackModel σ] [Separate σ]

theorem checkTurn (p : At img s 0x1d6 driveSP) (f : Driver img ed) (r : Constants s ed)
    (old : Saved s origin) (h : Batch s items.length turn) (bound : turn < 2^32)
    (rows : Pending s 0 items) (ptr : gpr s 14 = itemsAddr)
    (len : gpr s 15 = word d.length) (buf : Buffer s d) :
    ∃ t, if 5 ≤ turn ∧ fitsBatch d items then Admitted img s t turn d items else Exit img s t 3 := by
  obtain ⟨a,pa,ea⟩ := testTurn p f h bound
  have prev := p.same pa ea
  have next := prev.last
  by_cases last : turn < 5
  · rw [turnPC,ite_eq_left last] at next
    obtain ⟨t,q⟩ := limitExit next f (old.move prev.delta)
    have bad : ¬ (5 ≤ turn ∧ fitsBatch d items) := fun yes => (Nat.not_le.mpr last) yes.1
    exact ⟨t,by rw [ite_eq_right bad]; exact q.prepend prev.route⟩
  · rw [turnPC,ite_eq_right last] at next
    have more : 5 ≤ turn := by omega
    obtain ⟨t,q⟩ := capacity next f (r.move prev.delta) (old.move prev.delta)
      (h.keep prev.delta ((Fixed.refl s).same ea)) (moveRows rows prev.delta)
      (by rw [ea,ptr]) (by rw [ea,len]) (unchanged buf pa.mem)
    refine ⟨t,?_⟩
    by_cases fit : fitsBatch d items
    · rw [ite_eq_left fit] at q
      rw [ite_eq_left (And.intro more fit)]
      exact q.prepend prev
    · rw [ite_eq_right fit] at q
      have bad : ¬ (5 ≤ turn ∧ fitsBatch d items) := fun yes => fit yes.2
      rw [ite_eq_right bad]
      exact q.prepend prev.route

end Dispatch

end JobChannel.Controller
