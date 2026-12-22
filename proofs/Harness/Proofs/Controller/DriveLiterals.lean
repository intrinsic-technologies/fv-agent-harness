import Harness.Proofs.Controller.DriveConstants
import Harness.Proofs.Controller.DriveImage
import Harness.Proofs.Controller.PackedPrompt
import Harness.Proofs.Controller.Loaded

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000
namespace JobChannel.Controller.Slot2
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Kernel.Spec.Layout
open JobChannel.Startup.RingThree JobChannel.Startup.Window JobChannel.Startup.Virtual
open X86.Machine.Bindings.PhysicalAccess
open scoped JobChannel.Broker.Linked.Binary.Slot3
variable {a : Home} {live : Present} {m : Slot a live}
  {s t u origin : Cpu a live} {img : ByteArray} {i j n : Nat} {x v : Word} {b d : Bytes}

open JobChannel.Broker

open Writing
variable {ed : Edition} {seed : Ram} {p w : Cpu a pages} {cfg : Harness.Config}

def offset (ed : Edition) (base : Nat) :=
  (base - 0x1000) + (if ed.isCompact then 0 else 0x1f0)

theorem literalStored (ed : Edition) (l : Label) :
    Chunk (Built.image ed) (offset ed l.address) l.bytes ∧
    offset ed l.address + l.bytes.length ≤ ed.roSize := by
  refine ⟨Built.chunkAt ?_,?_⟩ <;> cases ed <;> cases l <;> exact of_decide_eq_true (by kernel_rfl)

theorem nameStored (ed : Edition) (tool : Harness.Tool) :
    let i := offset ed (0x1a70 + 12*tool.tag.toNat)
    Chunk (Built.image ed) i (shortName tool) ∧
    Chunk (Built.image ed) (i+11) [(shortName tool).length.toUInt8] ∧
    i + (shortName tool).length ≤ ed.roSize ∧ i + 12 ≤ ed.roSize := by
  intro i
  refine ⟨Built.chunkAt ?_,Built.chunkAt ?_,?_,?_⟩ <;>
    cases ed <;> cases tool <;> exact of_decide_eq_true (by kernel_rfl)

theorem Contains.stable {z : Cpu a pages} (h : Contains img ed z.external)
    (chunk : Chunk img i b) (fits : i+b.length ≤ ed.roSize) :
    Stable z (bump initialAddr i) b := by
  have end_ : initialAddr.toNat + ed.roSize ≤ seenAddr.toNat := by cases ed <;> dsimp only [Edition.roSize] <;> decide
  have top := seenAddr.isLt
  have start : 0 < initialAddr.toNat := by decide
  have address := bumpNat (x := initialAddr) (i := i) (by omega)
  refine ⟨h.source chunk fits,?_,.inl (by omega)⟩
  intro eq
  rw [eq] at address
  change 0 = _ at address
  omega

theorem texts (ed : Edition) : Routines (Built.image ed) ed :=
  ⟨Built.escape ed,Built.record ed,(Built.text ed).add,Built.dispatch ed⟩

end JobChannel.Controller.Slot2
