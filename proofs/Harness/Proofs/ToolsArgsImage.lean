import Harness.Proofs.ToolsArgsBytes
import Harness.Proofs.Tools.ElfBytes

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

namespace JobChannel.HTTPS.Agent.ToolsArgs
open Kernel.Spec.Elf
open ToolsElf (image sectionAt atOffset)
open JobChannel.Broker.Linked.Binary

open JobChannel.Startup

private theorem splitSlice {n : Nat} {bs : List UInt8} (size : Nat)
    (left : Slice image n (bs.take size))
    (right : Slice image (n+size) (bs.drop size)) : Slice image n bs := by
  have len := right.1
  rw [List.length_drop] at len
  refine ⟨by omega,fun i => ?_⟩
  by_cases h : i.val < size
  · have part := left.2 ⟨i.val,by rw [List.length_take]; omega⟩
    rw [List.getElem_take] at part
    exact part
  · have part := right.2 ⟨i.val-size,by rw [List.length_drop]; omega⟩
    simp only [List.getElem_drop,Nat.add_assoc,Nat.add_sub_of_le (Nat.le_of_not_lt h)] at part
    exact part

theorem hex4Found : hex4Code.found image := sectionAt (by decide +kernel)
theorem stringFound : stringCode.found image := by
  unfold Region.found
  refine splitSlice 256 (sectionAt (by decide +kernel)) ?_
  refine splitSlice 256 (sectionAt (by decide +kernel)) ?_
  refine splitSlice 256 (sectionAt (by decide +kernel)) ?_
  exact sectionAt (by decide +kernel)
theorem toolArgsFound : toolArgsCode.found image := by
  unfold Region.found
  refine splitSlice 256 (sectionAt (by decide +kernel)) ?_
  refine splitSlice 256 (sectionAt (by decide +kernel)) ?_
  refine splitSlice 256 (sectionAt (by decide +kernel)) ?_
  refine splitSlice 256 (sectionAt (by decide +kernel)) ?_
  refine splitSlice 256 (sectionAt (by decide +kernel)) ?_
  exact sectionAt (by decide +kernel)
theorem memcpyFound : memcpyCode.found image := sectionAt (by decide +kernel)
theorem memsetFound : memsetCode.found image := sectionAt (by decide +kernel)
theorem memcmpFound : memcmpCode.found image := sectionAt (by decide +kernel)
theorem strlenFound : strlenCode.found image := sectionAt (by decide +kernel)
theorem strcmpFound : strcmpCode.found image := sectionAt (by decide +kernel)
theorem strncmpFound : strncmpCode.found image := sectionAt (by decide +kernel)

private theorem roHeader {img : ByteArray} (bytes : ∀ n, baByte img n = atOffset n) :
    let ph := parsePhdr img 1
    1 < elfPhCount img ∧ ph.pType = 1 ∧ ph.pFlags = 4 ∧ ph.pVaddr = 0x100003000 ∧
      ph.pFilesz = 0x8670 ∧ ph.pOffset = 0x4000 := by
  simp only [parsePhdr, elfPhOff, elfPhCount, baU64LE, baU32LE, baU16LE, bytes]
  decide +kernel

theorem readOnlyData {addr : Nat} {data : List UInt8}
    (check : let off := addr - 0x100003000
      0x100003000 + off = addr ∧ off + data.length ≤ 0x8670 ∧
      ∀ i : Fin data.length, atOffset (0x4000 + off + i.val) = data[i.val]) :
    let ph := parsePhdr image 1
    let off := addr - ph.pVaddr
    1 < elfPhCount image ∧ ph.pType = 1 ∧ ph.pFlags = 4 ∧
      ph.pVaddr + off = addr ∧ off + data.length ≤ ph.pFilesz ∧
      ∀ i : Fin data.length, baByte image (ph.pOffset + off + i.val) = data[i.val] := by
  obtain ⟨count,ty,flags,start,size,offset⟩ := roHeader ToolsElf.byte
  refine ⟨count,ty,flags,?_,?_,?_⟩
  · rw [start]; exact check.1
  · rw [start,size]; exact check.2.1
  · intro i; rw [ToolsElf.byte,start,offset]; exact check.2.2 i

end JobChannel.HTTPS.Agent.ToolsArgs
