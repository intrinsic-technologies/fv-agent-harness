import Harness.Proofs.SectionBytes
import Harness.Proofs.Controller.PackedRead
import Harness.Proofs.Controller.File

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
namespace JobChannel.Controller.Built

open JobChannel.Startup Kernel.Spec.Elf
open JobChannel.Broker.Linked.Binary.Slot3 (segment)

theorem entryOf {img : ByteArray} {ed : Edition} (r : ∀ n, baByte img n = atOffset ed n)
    (sz : img.size = count ed) : EntryImage img := by
  have heads : baU16LE img 56 = 4 := by
    simp only [baU16LE,r]
    cases ed <;> exact of_decide_eq_true (by kernel_rfl)
  unfold EntryImage ValidUserElf elfPhCount
  rw [heads]
  simp only [base,offset,fileSize,ph,elfEntry,parsePhdr,elfPhOff,baU64LE,baU32LE,baU16LE,r,sz]
  clear heads r sz img
  cases ed <;> exact of_decide_eq_true (by kernel_rfl)

theorem startup (ed : Edition) : EntryImage (image ed) := entryOf (byte ed) (size ed)

theorem layoutOf {img : ByteArray} {ed : Edition} (r : ∀ n, baByte img n = atOffset ed n) :
    Layout img ed ∧ offset img = 0x1000 ∧ fileSize img = 0xc54 := by
  simp only [Layout,segment,offset,fileSize,ph,baU64LE,baU32LE,baU16LE,r]
  clear r img
  cases ed <;> exact of_decide_eq_true (by kernel_rfl)

theorem sectionAt {ed : Edition} {n : Nat} {bs : List UInt8}
    (ok : n + bs.length ≤ 0xc54 ∧
      ∀ i : Fin bs.length, atOffset ed (0x1000+(n+i.val)) = bs[i.val]) :
    Slice (image ed) n bs := by
  have layout := layoutOf (byte ed)
  refine ⟨by rw [layout.2.2]; exact ok.1,?_⟩
  intro i
  rw [byte,layout.2.1]
  exact ok.2 i

/-- Code bytes are determined by the layout alone. Check each region on
the packed template, without reducing the task or its validity proofs. -/
theorem regionOfTemplate (ed sample : Edition) (code : JobChannel.Broker.Linked.Binary.Region)
    (same : ed.isCompact = sample.isCompact)
    (within : code.base + code.bytes.length ≤ 0xc54 := by decide)
    (bytes : (List.range code.bytes.length).map
      (fun j => templateByte sample (0x1000 + (code.base+j))) = code.bytes := by kernel_rfl) :
    code.found (image ed) := by
  refine sectionAt ⟨within, ?_⟩
  intro i
  have hi := i.isLt
  have inFile : 0x1000 + (code.base + i.val) < count ed := by unfold count; omega
  have below : ¬ 0x2000 ≤ 0x1000 + (code.base + i.val) := by omega
  have fixed : templateByte ed = templateByte sample := by
    cases ed <;> cases sample <;> first | rfl | contradiction
  simp only [atOffset, inFile, below, false_and, ite_true, ite_false, fixed]
  exact Startup.sectionBytes (templateByte sample) bytes i

theorem text (ed : Edition) : Controller.Text (image ed) ed := by
  constructor <;> apply sectionAt <;> cases ed <;> exact of_decide_eq_true (by kernel_rfl)

end JobChannel.Controller.Built
