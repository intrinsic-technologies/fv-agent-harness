import Harness.Proofs.ServiceDecodeStack
import Harness.Spec.Service.HistorySegment

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open Provider (Value)

def fragment (first : Bool) : List Bytes → Bytes
  | [] => []
  | x :: xs => (if first then [] else [44]) ++ x ++ fragment false xs

def Piece (x : Bytes) (v : Value) : Prop := History.Segment x v.render

inductive Pieces : List Bytes → List Value → Prop where
  | nil : Pieces [] []
  | cons {x v xs vs} : Piece x v → Pieces xs vs → Pieces (x :: xs) (v :: vs)

theorem tail_segments {chunks : List Bytes} {out : List Value}
    (parts : Pieces chunks out) :
    History.Segment (fragment false chunks) (Provider.restTokens out) := by
  induction parts with
  | nil => exact History.Segment.empty
  | cons p _ ih =>
    simpa only [fragment, Bool.false_eq_true, ite_false, Provider.restTokens, List.map_cons,
      List.flatMap_cons, List.cons_append, List.nil_append] using
      (History.Segment.comma.append p).append ih

theorem fragment_segments {chunks : List Bytes} {out : List Value}
    (parts : Pieces chunks out) :
    History.Segment (fragment true chunks) (Provider.join (out.map Value.render)) := by
  cases parts with
  | nil => exact History.Segment.empty
  | cons p rest =>
    simpa only [fragment,ite_true, List.nil_append, List.map_cons, Provider.join,
      Provider.restTokens] using History.Segment.append p (tail_segments rest)

abbrev decoded : Word := 0x1009e7770
abbrev values : Word := 0x1008a7750
abbrev admittedAddr : Word := 0x1008a7748
abbrev arrayAddr : Word := 0x100de7770
abbrev sizeAddr : Word := 0x100de7774

def rowIndex (i : Nat) := BitVec.ofNat 64 (i * 5)
def cell (i k : Nat) := values + (rowIndex i <<< (2 : Nat)) + BitVec.ofNat 64 k

theorem rowAddress (i : Nat) :
    BitVec.ofNat 64 i + (BitVec.ofNat 64 i <<< (2 : Nat)) + 0#64 = rowIndex i := by
  rw [BitVec.add_zero,BitVec.shiftLeft_eq_mul_twoPow,rowIndex,
    show i * 5 = i + i*4 by omega,BitVec.ofNat_add,BitVec.ofNat_mul]
  rfl

theorem cell_nat {i k : Nat} (small : i ≤ 65536) (field : k ≤ 16) :
    (cell i k).toNat = 0x1008a7750 + i * 20 + k := by
  have v : values.toNat = 0x1008a7750 := rfl
  simp only [cell,rowIndex,BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,
    Nat.shiftLeft_eq,v]
  omega

theorem cell_area {i k : Nat} (small : i ≤ 65536) (field : k ≤ 16) :
    Area (cell i k) 4 := by
  right; right; left
  rw [cell_nat small field]
  omega

theorem stored_area : Area admittedAddr 4 ∧ Area arrayAddr 4 ∧ Area sizeAddr 4 := by
  unfold Area
  decide

variable {σ : Type} [PhysicalMemory σ] {m : σ} {raw : Bytes} {stop i j lo : Nat}
  {chunks : List Bytes} {first : Bool}

def field32 (m : σ) (x : Word) (n : Nat) : Prop :=
  memLoad m x 32 = BitVec.ofNat 32 n

inductive Chain (m : σ) (raw : Bytes) (stop : Nat) :
    Nat → Bool → Nat → List Bytes → Prop where
  | nil {first low} : Chain m raw stop stop first low []
  | cons {i first low a b j xs}
      (advance : i < j) (limit : j ≤ stop)
      (space : low + (if first then 0 else 1) ≤ a)
      (length : a < b) (fit : b ≤ raw.length)
      (next : field32 m (cell i 4) j)
      (start : field32 m (cell i 12) a) (finish : field32 m (cell i 16) b)
      (rest : Chain m raw stop j false b xs) :
      Chain m raw stop i first low ((raw.drop a).take (b-a) :: xs)

theorem Chain.bound (h : Chain m raw stop i first lo chunks) (start : lo ≤ raw.length) :
    lo + (fragment first chunks).length ≤ raw.length := by
  induction h with
  | nil => exact start
  | @cons i first low a b j xs advance limit space length fit next beginAt finish rest ih =>
    have := ih fit
    cases first <;>
      simp only [fragment,ite_true,Bool.false_eq_true,ite_false,List.length_append,List.length_nil,
        List.length_cons,List.length_take,List.length_drop] at space ⊢ <;> omega

theorem Chain.lt (h : Chain m raw stop i first lo chunks) :
    i < stop ↔ chunks ≠ [] := by
  cases h with
  | nil => simp
  | cons advance limit _ _ _ _ _ _ _ => exact ⟨fun _ h => (by cases h), fun _ => by omega⟩

structure Retained (m : σ) (raw : Bytes) (a stop : Nat) (chunks : List Bytes) : Prop where
  nonempty : 0 < raw.length
  bound : raw.length ≤ 4194304
  copy : Resident m decoded raw
  count : field32 m admittedAddr raw.length
  root : field32 m arrayAddr a
  size : field32 m sizeAddr (fragment true chunks).length
  table : field32 m (cell a 4) stop
  lower : a + 1 ≤ stop
  upper : stop ≤ 65537
  entries : Chain m raw stop (a+1) true 0 chunks

theorem Retained.sizeBound {a : Nat} (h : Retained m raw a stop chunks) :
    (fragment true chunks).length ≤ raw.length := by
  simpa only [Nat.zero_add] using h.entries.bound (Nat.zero_le _)

theorem Retained.slice {a b j : Nat} (h : Retained m raw j stop chunks) (lo : a < b)
    (hi : b ≤ raw.length) :
    Resident m (bump decoded a) ((raw.drop a).take (b-a)) := by
  have r := h.copy
  have eq : raw = raw.take a ++ raw.drop a := (List.take_append_drop a raw).symm
  rw [eq] at r
  have tail := r.tail
  rw [List.length_take,Nat.min_eq_left (by omega)] at tail
  exact tail.take _

end JobChannel.HTTPS.Agent.ServiceElf.Decode
