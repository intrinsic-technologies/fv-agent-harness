import Harness.Proofs.Controller.FirstCode
import Harness.Proofs.Broker.SlotImage
import Harness.Spec.Channel.Harness.Transcript

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
namespace JobChannel.Controller

open Kernel.Spec.Elf JobChannel.Startup
open JobChannel.Broker.Linked.Binary.Slot3 (segment)

def Edition.roSize : Edition → Nat | .compact _ => 0xbb1 | .extended _ => 0xda1
def Edition.afterStart : Edition → Nat | .compact _ => 0x320 | .extended _ => 0x510

theorem Edition.location (ed : Edition) :
    CoreTransfer.bump initialAddr ed.afterStart = ed.suffix := by
  cases ed <;> rfl

def Layout (img : ByteArray) (ed : Edition) : Prop :=
  baU16LE img 56 = 4 ∧
  segment img (ph img) 5 0x1000 0x100000000 0xc54 0xc54 ∧
  segment img (ph img+56) 4 0x2000 0x100001000 ed.roSize ed.roSize ∧
  segment img (ph img+112) 6 0x3000 0x100002000 0 0x3450a0 ∧
  baU32LE img (ph img + 168) = 0x6474e551

instance (img : ByteArray) (ed : Edition) : Decidable (Layout img ed) := by
  unfold Layout
  infer_instance

def Chunk (img : ByteArray) (offset : Nat) (b : Bytes) :=
  ∀ i : Fin b.length, baByte img (0x2000 + (offset+i.val)) = b[i.val]

instance (img : ByteArray) (offset : Nat) (b : Bytes) : Decidable (Chunk img offset b) := by
  unfold Chunk
  infer_instance

structure File (img : ByteArray) (ed : Edition) (cfg : Harness.Config) : Prop where
  image : EntryImage img
  code : Text img ed
  layout : Layout img ed
  firstLen : cfg.start.length = ed.length
  lastLen : cfg.last.length = suffixLength
  first : Chunk img 0 cfg.start
  last : Chunk img ed.afterStart cfg.last

theorem File.size {img : ByteArray} {ed : Edition} {cfg : Harness.Config}
    (h : File img ed cfg) : fileSize img = 0xc54 :=
  h.layout.2.1.2.2.2.2.1

theorem fragmentsFit (ed : Edition) :
    ed.length ≤ ed.roSize ∧ ed.afterStart + suffixLength ≤ ed.roSize ∧ ed.roSize ≤ 4096 := by
  cases ed <;> exact of_decide_eq_true (by kernel_rfl)

end JobChannel.Controller
