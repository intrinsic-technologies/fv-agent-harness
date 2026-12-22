import Kernel.Proofs.Read
import Kernel.Proofs.Write
import Kernel.Spec.PageTable

namespace Kernel.Proofs.Direct.SlotMap

open X86.Machine Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def table (slot : Fin 16) (p : Nat) : Addr :=
  c6iMetalLayout.slotPml4 slot + BitVec.ofNat 64 (4096 * p)

def cell (slot : Fin 16) (p : Nat) (i : Fin 512) : Addr :=
  table slot p + BitVec.ofNat 64 (8 * i.val)

def entry (m : Ram) (slot : Fin 16) (p : Nat) (i : Fin 512) : Addr :=
  ramReadU64 m (cell slot p i)

def link (slot : Fin 16) (p : Nat) : Addr := table slot p ||| 0x27

def nextPage (p : Nat) (i : Fin 512) : Option Nat :=
  if p = 0 ∧ i.val = 0 then some 1
  else if p = 1 ∧ i.val = 4 then some 2
  else if p = 1 ∧ 8 ≤ i.val ∧ i.val < 40 then some (35 + (i.val - 8))
  else if p = 2 ∧ i.val < 32 then some (3 + i.val)
  else none

def base4K (slot : Fin 16) (k : Nat) (l : Fin 512) : Addr :=
  c6iMetalLayout.slotBase slot + BitVec.ofNat 64 ((k * 512 + l.val) * 4096)

def offset2M (d : Nat) (k : Fin 512) : Nat := (d * 512 + k.val) * hugePageSize

def base2M (slot : Fin 16) (d : Nat) (k : Fin 512) : Addr :=
  c6iMetalLayout.slotBase slot + BitVec.ofNat 64 (userWindowSize + offset2M d k)

def NonUser (x : Addr) : Prop := (x &&& 5 == 5) = false

def Leaf (slot : Fin 16) (p : Nat) (i : Fin 512) (x : Addr) : Prop :=
  NonUser x ∨
    if p < 35 then x = base4K slot (p - 3) i ||| 0x67
    else offset2M (p - 35) i + hugePageSize ≤ hugeBytes slot ∧
      x = base2M slot (p - 35) i ||| 0xe7

def Allowed (slot : Fin 16) (p : Nat) (i : Fin 512) (x : Addr) : Prop :=
  if p < 3 then
    match nextPage p i with
    | some q => x = link slot q
    | none => NonUser x
  else Leaf slot p i x

def Holds (m : Ram) (slot : Fin 16) : Prop :=
  ∀ p, p < 67 → ∀ i, Allowed slot p i (entry m slot p i)

variable {m n : Ram} {slot : Fin 16} {p q : Nat} {i j : Fin 512} {x : Addr}

theorem table_geometry (slot : Fin 16) (hp : p < 67) :
    (table slot p).toNat = (c6iMetalLayout.slotPml4 slot).toNat + 4096 * p ∧
    (table slot p).toNat % 4096 = 0 ∧ (table slot p).toNat + 4096 ≤ 0x2090000 := by
  have hi : (c6iMetalLayout.slotPml4 slot).toNat + 0x48000 ≤ 0x2090000 :=
    (c6iMetalLayout_slotTables.2.2.2.2.1 slot).2
  have ha := (c6iMetalLayout_valid.slotPml4InPt slot).1.1
  unfold table
  rw [addr_sum _ _ (by omega)]
  omega

theorem cell_geometry (slot : Fin 16) (hp : p < 67) (i : Fin 512) :
    (cell slot p i).toNat =
      (c6iMetalLayout.slotPml4 slot).toNat + 4096 * p + 8 * i.val ∧
    (cell slot p i).toNat + 8 ≤ 0x2090000 := by
  obtain ⟨eq, _, hi⟩ := table_geometry slot hp
  unfold cell
  rw [addr_sum _ _ (by omega)]
  omega

theorem entry_frame (hf : Frame (c6iMetalLayout.slotTables slot).contains m n)
    (hp : p < 67) (i : Fin 512) : entry n slot p i = entry m slot p i := by
  apply hf.read_word8
  intro t ht
  obtain ⟨eq, hi⟩ := cell_geometry slot hp i
  change (c6iMetalLayout.slotPml4 slot).toNat ≤ _ ∧
    _ < (c6iMetalLayout.slotPml4 slot).toNat + 0x48000
  rw [addr_sum _ _ (by omega)]
  omega

theorem Holds.frame (h : Holds m slot)
    (hf : Frame (c6iMetalLayout.slotTables slot).contains m n) : Holds n slot := by
  intro p hp i
  rw [entry_frame hf hp]
  exact h p hp i

def initialWord (slot : Fin 16) (high : Addr) (low : Fin 512 → Addr)
    (p : Nat) (i : Fin 512) : Addr :=
  match nextPage p i with
  | some q => link slot q
  | none =>
    if p = 0 ∧ i.val = 256 then high
    else if p = 1 ∧ (i.val = 0 ∨ i.val = 2 ∨ i.val = 3) then low i
    else 0

end Kernel.Proofs.Direct.SlotMap
