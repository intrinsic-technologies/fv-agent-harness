import Harness.Proofs.Controller.DriveCode
import Harness.Proofs.Controller.UtfCode
import Harness.Proofs.Controller.Frame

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

namespace Writing
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {ed : Edition} {level off len count tag slot : Nat}
  {tail body token pre left right : Bytes} {mode : Bool} {ch : UInt8}
  {item : Harness.Item} {items : List Harness.Item} {call : Harness.Call}
  {keys : List Bytes} {cfg : Harness.Config}

def internal (ip : Nat) : Prop :=
  (0x100000020 ≤ ip ∧ ip < 0x100000b00) ∨ (0x100000b80 ≤ ip ∧ ip < 0x100000c54)

instance (ip : Nat) : Decidable (internal ip) := by unfold internal; infer_instance

def Ordinary (s : X86.State σ) := internal s.RIP.toNat

inductive Travel : X86.State σ → X86.State σ → Prop
  | nil (s : X86.State σ) : Travel s s
  | cons {s t u : X86.State σ} : Ordinary s → stepTo s t → Travel t u → Travel s u

section
omit [MemoryModel σ] [DataModel σ]

theorem Travel.walk (p : Travel s t) : Walk s t := by
  induction p with
  | nil => exact ⟨0,.nil _⟩
  | cons _ st _ ih => exact (walk_one st).join ih

theorem Travel.join (p : Travel s t) (q : Travel t u) : Travel s u := by
  induction p with
  | nil => exact q
  | cons m st _ ih => exact .cons m st (ih q)

theorem Travel.unique (p : Travel s t) (q : Travel s u)
    (a : ¬ Ordinary t) (b : ¬ Ordinary u) : t = u := by
  induction p with
  | nil =>
    cases q with
    | nil => rfl
    | cons h => exact False.elim (a h)
  | cons hp step _ ih =>
    cases q with
    | nil => exact False.elim (b hp)
    | cons _ other tail =>
      cases CoreTransfer.deterministic step other
      exact ih tail a

theorem Travel.step (rip : s.RIP = pcAt i) (go : stepTo s t)
    (range : internal (pcAt i).toNat := by decide) : Travel s t :=
  .cons (by rw [Ordinary,rip]; exact range) go (.nil _)

class PureCode (code : Region) : Prop where
  span : ∀ ip, (pcAt code.base).toNat ≤ ip →
    ip < (pcAt code.base).toNat + code.bytes.length → internal ip

instance : PureCode dispatchCode where
  span ip low high := .inl ⟨Nat.le_trans (by decide) low,
    Nat.lt_of_lt_of_le high (by decide)⟩

instance : PureCode appendCode where
  span ip low high := .inl ⟨Nat.le_trans (by decide) low,
    Nat.lt_of_lt_of_le high (by decide)⟩

instance : PureCode parseCode where
  span ip low high := .inl ⟨Nat.le_trans (by decide) low,
    Nat.lt_of_lt_of_le high (by decide)⟩

instance : PureCode utfCode where
  span ip low high := .inl ⟨Nat.le_trans (by decide) low,
    Nat.lt_of_lt_of_le high (by decide)⟩

instance : PureCode (recordCode ed) where
  span ip low high := .inl ⟨Nat.le_trans (by rw [recordBase]; decide) low,
    Nat.lt_of_lt_of_le high (by rw [recordBase, recordLength]; decide)⟩

instance : PureCode (escapeCode ed) where
  span ip low high := .inr ⟨Nat.le_trans (by rw [escapeBase]; decide) low,
    Nat.lt_of_lt_of_le high (by rw [escapeBase, escapeLength]; decide)⟩

instance : PureCode sendCode where
  span ip low high := .inl ⟨Nat.le_trans (by decide) low,
    Nat.lt_of_lt_of_le high (by decide)⟩

instance : PureCode prefixCode where
  span ip low high := .inl ⟨Nat.le_trans (by decide) low,
    Nat.lt_of_lt_of_le high (by decide)⟩

instance : PureCode inputMain where
  span ip low high := .inl ⟨Nat.le_trans (by decide) low,
    Nat.lt_of_lt_of_le high (by decide)⟩

theorem Travel.path [PureCode code] (p : LocalPath code s t) : Travel s t := by
  induction p with
  | nil => exact .nil _
  | cons m st _ ih => exact .cons (PureCode.span (code := code) _ m.1 m.2) st ih

end

omit [DataModel σ]

inductive CheckedTravel : X86.State σ → X86.State σ → Prop
  | nil (s : X86.State σ) : CheckedTravel s s
  | cons {s t u : X86.State σ} : Ordinary s → Compiled.Step s t → CheckedTravel t u → CheckedTravel s u

theorem CheckedTravel.forget (p : CheckedTravel s t) : Travel s t := by
  induction p with
  | nil => exact .nil _
  | cons m st _ ih => exact .cons m st.machine ih

instance : Coe (CheckedTravel s t) (Travel s t) := ⟨CheckedTravel.forget⟩

theorem CheckedTravel.join (p : CheckedTravel s t) (q : CheckedTravel t u) : CheckedTravel s u := by
  induction p with
  | nil => exact q
  | cons m st _ ih => exact .cons m st (ih q)

theorem CheckedTravel.step (rip : s.RIP = pcAt i) (go : Compiled.Step s t)
    (range : internal (pcAt i).toNat := by decide) : CheckedTravel s t :=
  .cons (by rw [Ordinary,rip]; exact range) go (.nil _)

theorem CheckedTravel.path [PureCode code] (p : Compiled.Route code s t) : CheckedTravel s t := by
  induction p with
  | nil => exact .nil _
  | cons m st _ ih => exact .cons (PureCode.span (code := code) _ m.1 m.2) st ih

end Writing

end JobChannel.Controller
