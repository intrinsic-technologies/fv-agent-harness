namespace Kernel.Spec.Layout

structure PhysRange where
  base : BitVec 64
  size : Nat
  deriving DecidableEq, Repr

def PhysRange.contains (r : PhysRange) (pa : BitVec 64) : Prop :=
  r.base.toNat ≤ pa.toNat ∧ pa.toNat < r.base.toNat + r.size

instance (r : PhysRange) (pa : BitVec 64) : Decidable (r.contains pa) := by
  unfold PhysRange.contains
  infer_instance

def PhysRange.nonEmptyAligned (r : PhysRange) : Prop :=
  0 < r.size ∧ r.base.toNat % 4096 = 0 ∧ r.size % 4096 = 0

def PhysRange.disjoint (a b : PhysRange) : Prop :=
  a.base.toNat + a.size ≤ b.base.toNat ∨ b.base.toNat + b.size ≤ a.base.toNat

/-- Start of the 3 GiB PCI MMIO hole. -/
def lowMemoryCeiling : Nat := 0xC0000000

/-- Bare-metal AWS ENA BAR0. -/
def enaBarSize : Nat := 0x2000
def enaBarLo   : Nat := 0xa8000000
def enaBarEnd  : Nat := 0xa8002000

def enaDmaBase       : Nat := 0x01600000
def enaAqBase        : Nat := enaDmaBase + 0x1000   -- Admin SQ (32 × 64 B)
def enaAcqBase       : Nat := enaDmaBase + 0x2000   -- Admin CQ (32 × 64 B)
def enaTxCqBase      : Nat := enaDmaBase + 0x3000   -- TX CQ (256 × 8 B)
def enaTxSqBase      : Nat := enaDmaBase + 0x4000   -- TX SQ (256 × 16 B, 4 KiB)
def enaRxCqBase      : Nat := enaDmaBase + 0x5000   -- RX CQ (256 × 16 B, 4 KiB)
def enaRxSqBase      : Nat := enaDmaBase + 0x6000   -- RX SQ (256 × 16 B, 4 KiB)
def enaAenqBase      : Nat := enaDmaBase + 0x7000   -- AENQ (16 × 64 B, 1 KiB)
def enaRingPageSize  : Nat := 0x1000
def enaRxBufBase     : Nat := enaDmaBase + 0x10000
def enaRxBufPoolSize : Nat := 32 * 2048
def enaTxBufBase     : Nat := enaDmaBase + 0x20000  -- TX staging pool; kernel uses id = 0
def enaTxBufPoolSize : Nat := 32 * 2048

/-- Upper bound of kernel BSS. -/
def canonicalMbiBase : Nat := 0x00800000

structure LayoutConfig where
  kernelCode       : PhysRange
  bootTables       : PhysRange     -- GDT, IDT, TSS (RSP0, IST1, IST2, IOPB), kernel stacks
  nicDma           : PhysRange
  pageTables       : PhysRange
  ramfsPool        : PhysRange
  slotBase         : Fin 16 → BitVec 64
  slotSize         : Fin 16 → Nat
  kernelPml4       : BitVec 64
  slotPml4         : Fin 16 → BitVec 64
  requiredPhysBits : Nat           -- minimum processor MAXPHYADDR

def LayoutConfig.slotRange (L : LayoutConfig) (i : Fin 16) : PhysRange :=
  ⟨L.slotBase i, L.slotSize i⟩

def cr3PhysAddr (cr3 : BitVec 64) : BitVec 64 :=
  cr3 &&& 0x000FFFFFFFFFF000#64

def LayoutConfig.activeSlotOfCR3 (L : LayoutConfig) (cr3 : BitVec 64) : Option (Fin 16) :=
  let pa := cr3PhysAddr cr3
  (List.finRange 16).find? (fun i => pa == L.slotPml4 i)

def PhysRange.fitsBelow (r : PhysRange) (limit : Nat) : Prop :=
  r.nonEmptyAligned ∧ r.base.toNat + r.size ≤ limit

def pageInside (container : PhysRange) (pa : BitVec 64) : Prop :=
  pa.toNat % 4096 = 0 ∧
  container.base.toNat ≤ pa.toNat ∧
  pa.toNat + 4096 ≤ container.base.toNat + container.size

structure LayoutConfig.Valid (L : LayoutConfig) : Prop where
  physBitsMax : L.requiredPhysBits ≤ 52
  physBitsMin : 32 ≤ L.requiredPhysBits
  kernelCodeFits : L.kernelCode.fitsBelow lowMemoryCeiling
  bootTablesFits : L.bootTables.fitsBelow lowMemoryCeiling ∧ 0x400000 ≤ L.bootTables.size
  nicDmaFits     : L.nicDma.fitsBelow lowMemoryCeiling
  pageTablesFits : L.pageTables.fitsBelow lowMemoryCeiling
  ramfsPoolFits  : L.ramfsPool.fitsBelow (2 ^ L.requiredPhysBits)
  slotsFit       : ∀ i : Fin 16, (L.slotRange i).fitsBelow (2 ^ L.requiredPhysBits)
  kernelPml4InPt : pageInside L.pageTables L.kernelPml4
  slotPml4InPt   : ∀ i : Fin 16, pageInside L.pageTables (L.slotPml4 i) ∧ L.slotPml4 i ≠ L.kernelPml4
  slotPml4Distinct : ∀ i j : Fin 16, i ≠ j → L.slotPml4 i ≠ L.slotPml4 j
  kernelRegionsDisjoint :
    L.kernelCode.disjoint L.bootTables ∧ L.kernelCode.disjoint L.nicDma ∧
    L.kernelCode.disjoint L.pageTables ∧ L.kernelCode.disjoint L.ramfsPool ∧
    L.bootTables.disjoint L.nicDma ∧ L.bootTables.disjoint L.pageTables ∧
    L.bootTables.disjoint L.ramfsPool ∧ L.nicDma.disjoint L.pageTables ∧
    L.nicDma.disjoint L.ramfsPool ∧ L.pageTables.disjoint L.ramfsPool
  slotsDisjointKernel : ∀ i : Fin 16,
    (L.slotRange i).disjoint L.kernelCode ∧
    (L.slotRange i).disjoint L.bootTables ∧
    (L.slotRange i).disjoint L.nicDma ∧
    (L.slotRange i).disjoint L.pageTables ∧
    (L.slotRange i).disjoint L.ramfsPool
  slotsPairwiseDisjoint : ∀ i j : Fin 16, i ≠ j → (L.slotRange i).disjoint (L.slotRange j)

/-- One slot reserves a PML4, PDPT, base PD, 32 PTs and 32 huge-page PDs plus padding. -/
def slotPtStride : Nat := 0x48000

def LayoutConfig.slotTables (L : LayoutConfig) (i : Fin 16) : PhysRange :=
  ⟨L.slotPml4 i, slotPtStride⟩

/-- 256 GiB AWS `c6i.metal`. Slot 0 (4 GiB) is the service; slots 1–5 (33 GiB each) are tools,
core and three children. `requiredPhysBits = 46` covers the 256 GiB RAM map and the PCIe bridge
BAR2 aperture. -/
def c6iMetalLayout : LayoutConfig where
  kernelCode := ⟨0x00200000#64, 0x01000000⟩
  bootTables := ⟨0x01200000#64, 0x00400000⟩
  nicDma     := ⟨0x01600000#64, 0x00400000⟩
  pageTables := ⟨0x01A00000#64, 0x20000000⟩  -- covers 256 GiB of 4 KiB pages
  ramfsPool  := ⟨0x100000000#64, 43 * 2^30⟩
  slotBase   := fun i => BitVec.ofNat 64 (
    (if i.val = 0 then 47
     else if i.val < 6 then 51 + (i.val - 1) * 33
     else 216 + (i.val - 6) * 4) * 2^30)
  slotSize   := fun i => (if 1 ≤ i.val ∧ i.val < 6 then 33 else 4) * 2^30
  kernelPml4 := 0x01A00000#64
  slotPml4   := fun i => BitVec.ofNat 64 (0x01C10000 + i.val * slotPtStride)
  requiredPhysBits := 46

theorem c6iMetalLayout_valid : c6iMetalLayout.Valid where
  physBitsMax := by unfold c6iMetalLayout; decide
  physBitsMin := by unfold c6iMetalLayout; decide
  kernelCodeFits := by unfold PhysRange.fitsBelow PhysRange.nonEmptyAligned lowMemoryCeiling c6iMetalLayout; decide
  bootTablesFits := by unfold PhysRange.fitsBelow PhysRange.nonEmptyAligned lowMemoryCeiling c6iMetalLayout; decide
  nicDmaFits := by unfold PhysRange.fitsBelow PhysRange.nonEmptyAligned lowMemoryCeiling c6iMetalLayout; decide
  pageTablesFits := by unfold PhysRange.fitsBelow PhysRange.nonEmptyAligned lowMemoryCeiling c6iMetalLayout; decide
  ramfsPoolFits := by unfold PhysRange.fitsBelow PhysRange.nonEmptyAligned c6iMetalLayout; decide
  slotsFit := by unfold LayoutConfig.slotRange PhysRange.fitsBelow PhysRange.nonEmptyAligned c6iMetalLayout; decide
  kernelPml4InPt := by unfold pageInside c6iMetalLayout; decide
  slotPml4InPt := by unfold pageInside c6iMetalLayout; decide
  slotPml4Distinct := by unfold c6iMetalLayout; decide
  kernelRegionsDisjoint := by unfold PhysRange.disjoint c6iMetalLayout; decide
  slotsDisjointKernel := by unfold LayoutConfig.slotRange PhysRange.disjoint c6iMetalLayout; decide
  slotsPairwiseDisjoint := by unfold LayoutConfig.slotRange PhysRange.disjoint c6iMetalLayout; decide

theorem c6iMetalLayout_slotBounds : ∀ i : Fin 16,
    47 * 2^30 ≤ (c6iMetalLayout.slotRange i).base.toNat ∧
    (c6iMetalLayout.slotRange i).base.toNat + (c6iMetalLayout.slotRange i).size ≤ 256 * 2^30 ∧
    (c6iMetalLayout.slotRange i).base.toNat % 0x200000 = 0 ∧
    (c6iMetalLayout.slotRange i).size % 0x200000 = 0 := by decide

/-- The slot table reservations stop before the high direct-map PDs. -/
theorem c6iMetalLayout_slotTables :
    0x3000 + 32 * 4096 = 0x23000 ∧ 0x23000 + 32 * 4096 ≤ slotPtStride ∧
    (c6iMetalLayout.slotPml4 15).toNat + slotPtStride = 0x2090000 ∧
    0x2090000 < c6iMetalLayout.pageTables.base.toNat + 0x700000 ∧
    (∀ i : Fin 16, c6iMetalLayout.pageTables.base.toNat ≤ (c6iMetalLayout.slotPml4 i).toNat ∧
      (c6iMetalLayout.slotPml4 i).toNat + slotPtStride ≤ 0x2090000) ∧
    (∀ i j : Fin 16, i ≠ j → (c6iMetalLayout.slotTables i).disjoint (c6iMetalLayout.slotTables j)) := by
  unfold PhysRange.disjoint
  decide

end Kernel.Spec.Layout
