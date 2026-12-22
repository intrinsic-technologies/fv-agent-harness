import Kernel.Spec.Layout
import Kernel.Spec.Elf
import Kernel.Spec.Platform

namespace Kernel.Spec.PageTable

open X86.Machine Kernel.Spec.Layout Kernel.Spec.Elf Kernel.Spec.Platform

/-- Virtual address of the service startup handoff page. -/
def privateVA : Nat := 0x103ef0000

def privatePage : PhysRange :=
  ⟨c6iMetalLayout.slotBase 0 + BitVec.ofNat 64 (privateVA - USER_VA_BASE), 4096⟩

inductive UserLeaf where
  | page4K (base : BitVec 64) (writable : Bool)
  | page2M (base : BitVec 64) (writable : Bool)
  | page1G (base : BitVec 64) (writable : Bool)
  deriving DecidableEq, Repr

def UserLeaf.covers (leaf : UserLeaf) (pa : BitVec 64) : Prop :=
  match leaf with
  | .page4K b _ => b.toNat / 4096 = pa.toNat / 4096
  | .page2M b _ => b.toNat / 2 ^ 21 = pa.toNat / 2 ^ 21
  | .page1G b _ => b.toNat / 2 ^ 30 = pa.toNat / 2 ^ 30

@[inline] def ptEntry (m : Ram) (root : BitVec 64) (idx : Fin 512) : BitVec 64 :=
  ramReadU64 m (cr3PhysAddr root + BitVec.ofNat 64 (8 * idx.val))

def vaIndices (va : Nat) : Fin 512 × Fin 512 × Fin 512 × Fin 512 :=
  (⟨(va / 2 ^ 39) % 512, Nat.mod_lt _ (by decide)⟩,
   ⟨(va / 2 ^ 30) % 512, Nat.mod_lt _ (by decide)⟩,
   ⟨(va / 2 ^ 21) % 512, Nat.mod_lt _ (by decide)⟩,
   ⟨(va / 4096) % 512, Nat.mod_lt _ (by decide)⟩)

/-- `5` is `P | U/S`, `2` is `RW`, and `128` is the PS bit (bit 7), reserved in a PML4E. -/
def walkUserIndices (m : Ram) (root : BitVec 64) (i j k l : Fin 512) :
    Except Unit (Option UserLeaf) := do
  let isUser e := e &&& 5 == 5
  let isLarge e := e &&& 128 != 0
  let isWritable e := e &&& 2 == 2
  let e4 := ptEntry m root i
  if !isUser e4 then return none
  if isLarge e4 then throw ()
  let e3 := ptEntry m e4 j
  if !isUser e3 then return none
  if isLarge e3 then
    return some (.page1G (cr3PhysAddr e3) (isWritable e4 && isWritable e3))
  let e2 := ptEntry m e3 k
  if !isUser e2 then return none
  if isLarge e2 then
    return some (.page2M (cr3PhysAddr e2) (isWritable e4 && isWritable e3 && isWritable e2))
  let e1 := ptEntry m e2 l
  if !isUser e1 then return none
  return some (.page4K (cr3PhysAddr e1)
    (isWritable e4 && isWritable e3 && isWritable e2 && isWritable e1))

/-- Assumes `va < 2 ^ 48`. -/
def walkUserVa (m : Ram) (root : BitVec 64) (va : Nat) : Except Unit (Option UserLeaf) :=
  let (i, j, k, l) := vaIndices va
  walkUserIndices m root i j k l

def dmaAddressUnmapped (m : Ram) (pa : BitVec 64) : Prop :=
  ∀ (slot : Fin 16) (i j k l : Fin 512),
    match walkUserIndices m (c6iMetalLayout.slotPml4 slot) i j k l with
    | .error () => False
    | .ok none => True
    | .ok (some leaf) => ¬ leaf.covers pa

def userWindowSize : Nat := 0x4000000
def hugePageSize : Nat := 0x200000
def hugeVaBase : Nat := 0x200000000
def hugeBytes (slot : Fin 16) : Nat :=
  min (32 * 2^30) (c6iMetalLayout.slotSize slot - userWindowSize)

def hugeVa (slot : Fin 16) (va : Nat) : Prop :=
  hugeVaBase ≤ va ∧ va < hugeVaBase + hugeBytes slot

def hugePageInside (slot : Fin 16) (base : BitVec 64) : Prop :=
  let r := c6iMetalLayout.slotRange slot
  base.toNat % hugePageSize = 0 ∧
  r.base.toNat + userWindowSize ≤ base.toNat ∧
  base.toNat + hugePageSize ≤ r.base.toNat + r.size

theorem privatePage_layout :
    privatePage.base = c6iMetalLayout.slotBase 0 + 0x3ef0000#64 ∧
    pageInside (c6iMetalLayout.slotRange 0) privatePage.base ∧
    privatePage.base.toNat + privatePage.size ≤ (c6iMetalLayout.slotRange 0).base.toNat + userWindowSize ∧
    (∀ i : Fin 16, i ≠ 0 → privatePage.disjoint (c6iMetalLayout.slotRange i)) := by
  unfold pageInside PhysRange.disjoint
  decide

theorem hugePageInside.disjoint {slot : Fin 16} {base : BitVec 64} {r : PhysRange}
    (h : hugePageInside slot base) (hd : (c6iMetalLayout.slotRange slot).disjoint r) :
    (⟨base, hugePageSize⟩ : PhysRange).disjoint r := by
  unfold hugePageInside at h
  unfold PhysRange.disjoint at hd ⊢
  dsimp only at h ⊢
  omega

def userMappingsConfined (s : PlatformState) (slot : Fin 16) : Prop :=
  ∀ i j k l : Fin 512,
    match walkUserIndices s.cpu.external (c6iMetalLayout.slotPml4 slot) i j k l with
    | .ok none => True
    | .ok (some (.page4K base _)) =>
      pageInside (c6iMetalLayout.slotRange slot) base ∧
      (base = privatePage.base →
        slot = 0 ∧ (((i.val * 512 + j.val) * 512 + k.val) * 512 + l.val) * 4096 = privateVA)
    | .ok (some (.page2M base _)) =>
      hugePageInside slot base ∧ hugeVa slot (((i.val * 512 + j.val) * 512 + k.val) * hugePageSize)
    | .ok (some (.page1G ..)) | .error () => False

def serviceStartPageMapped (s : PlatformState) : Prop :=
  walkUserVa s.cpu.external (c6iMetalLayout.slotPml4 0) privateVA =
    .ok (some (.page4K privatePage.base true))

def userByteAddress (m : Ram) (slot : Fin 16) (va : Nat) (w : Bool) (pa : BitVec 64) : Prop :=
  match walkUserVa m (c6iMetalLayout.slotPml4 slot) va with
  | .ok (some (.page4K base writable)) =>
    writable = w ∧ USER_VA_BASE ≤ va ∧ va < USER_VA_BASE + userWindowSize ∧
    pageInside (c6iMetalLayout.slotRange slot) base ∧ pa = base + BitVec.ofNat 64 (va % 4096)
  | .ok (some (.page2M base writable)) =>
    writable = w ∧ hugeVa slot va ∧ hugePageInside slot base ∧
    pa = base + BitVec.ofNat 64 (va % hugePageSize)
  | _ => False

theorem userByteAddress_in_slot {m : Ram} {slot : Fin 16} {va : Nat} {w : Bool} {pa : BitVec 64}
    (h : userByteAddress m slot va w pa) : (c6iMetalLayout.slotRange slot).contains pa := by
  have hend := (c6iMetalLayout_slotBounds slot).2.1
  unfold userByteAddress at h
  unfold PhysRange.contains
  split at h
  · obtain ⟨_, _, _, ⟨_, hlo, hhi⟩, rfl⟩ := h
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · obtain ⟨_, _, ⟨_, hlo, hhi⟩, rfl⟩ := h
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hugePageSize] at hhi ⊢
    omega
  · contradiction

/-- Network requests use the service root (slot 0). -/
def userMappedByte (m : Ram) (va : Nat) (v : UInt8) (slot : Fin 16 := 0) : Prop :=
  ∃ w pa, userByteAddress m slot va w pa ∧ PhysicalMemory.read m pa = some v

end Kernel.Spec.PageTable
