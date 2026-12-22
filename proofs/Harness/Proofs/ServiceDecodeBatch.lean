import Harness.Proofs.ServiceDecodeQuoteProvider
import Harness.Proofs.ServiceDecodeLabel
import Harness.Proofs.ServiceDecodeUnpack
import Harness.Proofs.ServiceDecodeFunction
set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP savedMemory libSpill writePrefix)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {m m' : σ} {i j k a stop pc : Nat} {x : Word}
  {raw buf bs xs ys : Bytes} {chunks : List Bytes}

variable {P Q : Nat → Prop} {c : Region} {ancestor : X86.State σ} {n l : Nat}
variable {seen : List Bytes} {opt : Option Bytes} {v : Nat}

variable {items : List Item} {item : Item} {num : Nat}

def BatchArea (s : X86.State σ) (j : Nat) :=
  (stackPtr s).toNat ≤ j+488 ∧ j+320 < (stackPtr s).toNat

structure Batch (s : X86.State σ) (m : σ) (items : List Item) : Prop where
  row : items.length ≤ 8
  cap : (serialize items).length ≤ 1048576
  count : field32 m (frameAt s 480) items.length
  size : field32 m (frameAt s 476) (serialize items).length
  records : Records s m 0 items

def TableAway (P : Nat → Prop) := ∀ j, 0x1008a7750 ≤ j → j < 0x100de7770 → ¬ P j

def RecordsAway (P : Nat → Prop) (s : X86.State σ) (n : Nat) :=
  ∀ j, (stackPtr s).toNat ≤ j+480 → j+480 < (stackPtr s).toNat+20*n → ¬ P j

theorem Reference.move (h : Reference m i k bs) (d : Changed m m' P)
    (off : TableAway P) : Reference m' i k bs := by
  have := h.fits
  have b : decoded.toNat = 0x1009e7770 := rfl
  have := bump_nat decoded k (by omega)
  exact ⟨h.small,d.table (fun j lo hi => off j lo (by omega)) h.small (by decide) h.off,h.fits,
    d.bytes h.bytes (by omega) (fun j lo hi => off j (by omega) (by omega))⟩

theorem recordMove (p : ReplyArgs s) (h : field32 m (recordAt s i k) n)
    (d : Changed m m' P) (off : RecordsAway P s num) (lt : i < num)
    (le : num ≤ 8) (field : k ≤ 16) : field32 m' (recordAt s i k) n := by
  have := p.recordNat (i := i) (by omega) field
  have := p.depth
  have := p.room.2
  exact (d.load _ _ (by omega) (fun j lo hi => off j (by omega) (by omega))).trans h

theorem Payload.move (h : Payload s m i bs) (p : ReplyArgs s) (d : Changed m m' P)
    (away : TableAway P) (off : RecordsAway P s num) (lt : i < num) (le : num ≤ 8) :
    Payload s m' i bs := by
  obtain ⟨j,l,ref,loc,len⟩ := h
  exact ⟨j,l,ref.move d away,recordMove p loc d off lt le (by decide),
    recordMove p len d off lt le (by decide)⟩

theorem Staged.move (h : Staged s m i item) (p : ReplyArgs s) (d : Changed m m' P)
    (away : TableAway P) (off : RecordsAway P s num) (lt : i < num) (le : num ≤ 8) :
    Staged s m' i item := by
  cases h with
  | message tag id data =>
    exact .message (recordMove p tag d off lt le (by decide))
      (recordMove p id d off lt le (by decide)) (data.move p d away off lt le)
  | call tag pos id len ref data =>
    exact .call (recordMove p tag d off lt le (by decide)) pos
      (recordMove p id d off lt le (by decide)) (recordMove p len d off lt le (by decide))
      (ref.move d away) (data.move p d away off lt le)

theorem Records.move (h : Records s m i items) (p : ReplyArgs s) (d : Changed m m' P)
    (away : TableAway P) (off : RecordsAway P s num) (bound : i+items.length ≤ num) (le : num ≤ 8) :
    Records s m' i items := by
  induction h with
  | nil => exact .nil
  | cons data _ ih =>
    rw [List.length_cons] at bound
    exact .cons (data.move p d away off (by omega) le) (ih (by omega))

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem Records.appendOne (h : Records s m i items) (next : Staged s m (i+items.length) item) :
    Records s m i (items ++ [item]) := by
  induction h with
  | nil => exact .cons next .nil
  | @cons n x xs data _ ih =>
    rw [List.length_cons,show n+(xs.length+1) = n+1+xs.length by omega] at next
    exact .cons data (ih next)

theorem Batch.move (h : Batch s m items) (p : ReplyArgs s) (d : Changed m m' P)
    (away : TableAway P) (off : ∀ j, BatchArea s j → ¬ P j) : Batch s m' items := by
  have := p.depth
  have := p.room.2
  have := p.localNat 480 (by decide)
  have := p.localNat 476 (by decide)
  have := h.row
  exact ⟨h.row,h.cap,(d.load _ _ (by omega) (fun j lo hi => off j (by unfold BatchArea; omega))).trans h.count,
    (d.load _ _ (by omega) (fun j lo hi => off j (by unfold BatchArea; omega))).trans h.size,
    h.records.move p d away (num := items.length)
      (fun j lo hi => off j (by unfold BatchArea; omega)) (by omega) h.row⟩

omit [Bindings] in
theorem batchLength (items : List Item) (x : Item) :
    (serialize (items ++ [x])).length = (serialize items).length + x.encode.length := by
  simp only [serialize,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.length_cons,List.length_append]
  omega

end JobChannel.HTTPS.Agent.ServiceElf.Decode
