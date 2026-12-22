import Harness.Proofs.Controller.SlotImage
import Harness.Proofs.Broker.SlotPlacement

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

variable {ed : Edition} {cfg : Harness.Config}

def prepared (a : Home) (img : ByteArray) (ed : Edition) (seed : Ram) : Ram :=
  place a (place a (place a (place a seed Startup.entry (Slot3.program img))
    initialAddr (constants img ed)) seenAddr blank) Slot3.stackPage pageData

def start (a : Home) (img : ByteArray) (ed : Edition) (seed : Ram) : Cpu a pages :=
  Virtual.initial a pages (prepared a img ed seed) Slot3.regs Startup.entry

structure Contains (img : ByteArray) (ed : Edition) (m : Slot a pages) : Prop where
  code : Resident m Startup.entry (Slot3.program img)
  constants : Resident m initialAddr (Slot2.constants img ed)
  zero : Resident m seenAddr blank
  stack : Resident m Slot3.stackPage pageData

theorem installed (a : Home) (seed : Ram) (f : File img ed cfg) :
    Contains img ed (start a img ed seed).external := by
  have code := codeSpan f
  have ro := roSpan img ed
  have next : Startup.entry.toNat + (Slot3.program img).length ≤ initialAddr.toNat := by
    rw [Slot3.codeLen,f.size]; decide
  have limit : initialAddr.toNat + (constants img ed).length ≤ seenAddr.toNat := by
    rw [roLen]; cases ed <;> dsimp only [Edition.roSize] <;> decide
  have last : seenAddr.toNat + blank.length ≤ Slot3.stackPage.toNat := by
    rw [blankLen]; decide
  refine ⟨install_preserves ?_,install_preserves ?_,install_preserves ?_,
    install_preserves (placed_bytes pageSpan a _)⟩
  · exact place_after pageSpan code (.inr (by omega)) (place_after blankSpan code
      (.inr (by omega)) (place_after ro code (.inr next) (placed_bytes code a _)))
  · exact place_after pageSpan ro (.inr (by omega))
      (place_after blankSpan ro (.inr limit) (placed_bytes ro a _))
  · exact place_after pageSpan blankSpan (.inr last) (placed_bytes blankSpan a _)

variable {z : Cpu a pages}

theorem Contains.mapped (h : Contains img ed z.external) (f : File img ed cfg) :
    Mapped img z := by
  intro i hi
  have base := f.image.2.2.2.2.1
  have bound : i < (Slot3.program img).length := by rwa [Slot3.codeLen]
  have found := h.code i bound
  simp only [Slot3.program,List.getElem_ofFn] at found
  dsimp only
  rw [base]
  refine ⟨?_,found⟩
  change (bump Startup.entry i).toNat < ceiling
  rw [advanced (codeSpan f) (by omega)]
  rw [f.size] at hi
  change 0x100000000 + i < 0x104000000
  omega

end JobChannel.Controller.Slot2
