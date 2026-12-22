import X86Proofs.Refine.Field

namespace Kernel.Proofs.SymbolRegions

open Prelude X86Proofs.Refine

def curSlotRegion : MemoryRegion := ⟨0x20d1f0, 0x4⟩

def nextPidRegion : MemoryRegion := ⟨0x20d1f4, 0x4⟩

def fpuOwnerRegion : MemoryRegion := ⟨0x20d1f8, 0x4⟩

def procsRegion : MemoryRegion := ⟨0x20d210, 0x3900⟩

def ofilesRegion : MemoryRegion := ⟨0x211d60, 0xc00⟩

def pipesRegion : MemoryRegion := ⟨0x212960, 0x10180⟩

def inodesRegion : MemoryRegion := ⟨0x222ae0, 0x206800⟩

def blkHintRegion : MemoryRegion := ⟨0x4292e8, 0x8⟩

def blkBitmapRegion : MemoryRegion := ⟨0x429300, 0x200000⟩

def procRegions : List MemoryRegion :=
  [curSlotRegion, nextPidRegion, fpuOwnerRegion, procsRegion]

def fdRegions : List MemoryRegion := [ofilesRegion, pipesRegion]

def fdInvSupport : List MemoryRegion := [procsRegion, ofilesRegion, pipesRegion]

def ramfsInvSupport : List MemoryRegion := [inodesRegion, blkBitmapRegion, blkHintRegion]

def secretMetaRegions : List MemoryRegion := [inodesRegion, blkBitmapRegion, ofilesRegion]

end Kernel.Proofs.SymbolRegions
