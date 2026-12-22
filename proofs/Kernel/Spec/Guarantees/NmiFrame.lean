import Kernel.Spec.Guarantees.Common

namespace Kernel.Spec.Guarantees
open X86 X86.Machine X86.Helpers Kernel.Spec.Layout Kernel.Spec.PacketFilter
open Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.Statement

/-- `maxNmiSteps` bounds the platform steps from delivery through `IRETQ`. -/
structure InterruptProfile where
  nmiStack    : PhysRange
  maxNmiSteps : Nat

def InterruptProfile.WellFormed (L : LayoutConfig) (prof : InterruptProfile) : Prop :=
  let r := prof.nmiStack
  40 ≤ r.size ∧ r.size ≤ 4096 ∧
  L.bootTables.base.toNat + (DescriptorTables L).size ≤ r.base.toNat ∧
  r.base.toNat + r.size ≤ L.bootTables.base.toNat + 0x10000 ∧
  r.base.toNat + r.size ≤ L.bootTables.base.toNat + L.bootTables.size ∧
  (∀ pa : BitVec 64, r.contains pa → ¬ TrapFrameBytes L pa)

def NmiFrameBytes (prof : InterruptProfile) (pa : BitVec 64) : Prop :=
  let top := prof.nmiStack.base.toNat + prof.nmiStack.size
  top - 40 ≤ pa.toNat ∧ pa.toNat < top

def nmiFrameAddresses (prof : InterruptProfile) : List (BitVec 64) :=
  let base := prof.nmiStack.base.toNat + prof.nmiStack.size - 40
  (List.range 40).map fun i => BitVec.ofNat 64 (base + i)

theorem perm_nmiFrameAddresses_subset {prof : InterruptProfile}
    (hfit : prof.nmiStack.base.toNat + prof.nmiStack.size < 2 ^ 64)
    (h40 : 40 ≤ prof.nmiStack.size)
    {stores : List (BitVec 64 × UInt8)}
    (hperm : (stores.map Prod.fst).Perm (nmiFrameAddresses prof)) :
    ∀ pa v, (pa, v) ∈ stores → NmiFrameBytes prof pa := by
  intro pa v hmem
  have hfst : pa ∈ stores.map Prod.fst := List.mem_map.mpr ⟨(pa, v), hmem, rfl⟩
  have hin : pa ∈ nmiFrameAddresses prof := hperm.subset hfst
  unfold nmiFrameAddresses at hin
  rcases List.mem_map.mp hin with ⟨i, hi, rfl⟩
  rw [List.mem_range] at hi
  unfold NmiFrameBytes
  have hlt : prof.nmiStack.base.toNat + prof.nmiStack.size - 40 + i < 2 ^ 64 := by omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

/-- `RF`, which hardware may set when interrupting a repeated string operation. -/
def RF_MASK : BitVec 64 := 0x10000#64

def expectedNmiSavedRflags (c : X86.State Ram) : BitVec 64 :=
  if c.Repeat_String_Operation then BitVec.or c.RFLAGS RF_MASK else c.RFLAGS

def NmiSavedFrameAt (prof : InterruptProfile) (pre : X86.State Ram) (ram : Ram) : Prop :=
  let base := BitVec.ofNat 64 (prof.nmiStack.base.toNat + prof.nmiStack.size - 40)
  ramReadU64 ram base = pre.RIP ∧
  ramReadU64 ram (base + 8#64) = BitVec.zeroExtend 64 pre.CS.selector ∧
  ramReadU64 ram (base + 16#64) = expectedNmiSavedRflags pre ∧
  ramReadU64 ram (base + 24#64) = regRsp pre ∧
  ramReadU64 ram (base + 32#64) = BitVec.zeroExtend 64 pre.SS.selector

def ResumesAs (b c : X86.State Ram) : Prop :=
  c.CPL = b.CPL ∧
  c.RIP = b.RIP ∧
  c.GPR = b.GPR ∧
  BitVec.and c.RFLAGS (~~~RF_MASK) = BitVec.and b.RFLAGS (~~~RF_MASK) ∧
  VectorFpRegsEq c b ∧
  c.CR2 = b.CR2 ∧ c.DR6 = b.DR6 ∧
  c.CS.selector = b.CS.selector ∧
  c.SS.selector = b.SS.selector ∧
  Get_Segment_Base c.FS = Get_Segment_Base b.FS ∧
  Get_Segment_Base c.GS = Get_Segment_Base b.GS ∧
  SystemRegistersEq b c

end Kernel.Spec.Guarantees
