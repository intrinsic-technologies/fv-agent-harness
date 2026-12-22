import Harness.Proofs.Controller.DispatchRow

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
variable {pipe : Harness.Pipe} {signals : List Signal} {stop mid : Stop σ}
  {entryPc returnPc' : Nat} {stream : Bytes} {outcome : Harness.Transfer}
  {caller copy other : X86.State σ}

open Parsing

structure Scratch (s t : X86.State σ) : Prop where
  change : Binary.Change s t resultAddr.toNat (upper driveSP)
  keys : ∀ x : Word, key 0 ≤ x.toNat → x.toNat < key 4096 →
    PhysicalMemory.read t.external x = PhysicalMemory.read s.external x

theorem Scratch.still (eq : t.external = s.external) : Scratch s t :=
  ⟨.still eq,fun _ _ _ => by rw [eq]⟩

theorem Scratch.join (p : Scratch s t) (q : Scratch t u) : Scratch s u :=
  ⟨p.change.then q.change,fun x lo hi => (q.keys x lo hi).trans (p.keys x lo hi)⟩

theorem Scratch.stack (ch : Binary.Change s t lo hi)
    (above : key 4096 ≤ lo := by decide) (below : hi ≤ upper driveSP := by decide) : Scratch s t :=
  ⟨ch.expand (Nat.le_trans (by decide) above) below,
    fun x _ lt => ch.other x (.inl (Nat.lt_of_lt_of_le lt above))⟩

theorem Scratch.io (ch : Binary.Change s t lo hi)
    (above : resultAddr.toNat ≤ lo := by decide) (below : hi ≤ key 0 := by decide) : Scratch s t :=
  ⟨ch.expand above (Nat.le_trans below (by decide)),
    fun x le _ => ch.other x (.inr (Nat.le_trans below le))⟩

theorem Scratch.buf (m : Scratch s t) (h : Buffer s d) : Buffer t d :=
  h.later m.change (by decide) (by decide)

theorem Scratch.index (m : Scratch s t) (q : Index s n turn idx)
    (bp : gpr t 5 = gpr s 5) (round : gpr t 3 = gpr s 3)
    (next : gpr t 14 = gpr s 14) : Index t n turn idx :=
  ⟨⟨(lowerLoad m.change).trans q.count,q.size,bp.trans q.bp,round.trans q.round⟩,
    next.trans q.atRow⟩

theorem Scratch.id (m : Scratch s t) (h : KeyAt s k d) : KeyAt t k d := by
  have lo := keyOrder (Nat.zero_le k)
  have hi := keyOrder (i := k+1) (j := 4096) h.limit
  rw [keyNext] at hi
  have first := idNat (off := 0) h.limit (by decide)
  have data := idNat (off := 1) h.limit (by decide)
  have bound : key 4096 ≤ 2^64 := by decide
  have len : d.length ≤ 64 := h.fits.2
  refine ⟨h.limit,h.fits,Eq.trans ?_ h.length,?_⟩
  · apply memLoad_congr
    intro i lt
    have zero : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt)
    subst i
    unfold memByte
    rw [m.keys] <;> rw [BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega
  · intro i lt
    rw [m.keys]
    · exact h.bytes _ lt
    all_goals rw [bumpNat (by omega)]; omega

theorem Scratch.known (m : Scratch s t) (h : Known s keys) : Known t keys :=
  ⟨h.fit,(lowerLoad m.change).trans h.count,fun i lt => m.id (h.table i lt)⟩

theorem Scratch.context (m : Scratch s t) (h : Context s origin ed cfg keys) :
    Context t origin ed cfg keys :=
  ⟨Upper.move h.saved m.change (by decide),h.prompt.later m.change (by decide),
   h.constants.later m.change (by decide),m.known h.known⟩

end Dispatch

end JobChannel.Controller
