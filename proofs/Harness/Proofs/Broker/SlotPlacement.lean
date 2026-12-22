import Harness.Proofs.Broker.SlotImage

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000
namespace JobChannel.Broker.Linked.Binary.Slot3
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Kernel.Spec.Layout
open JobChannel.Startup.RingThree JobChannel.Startup.Window JobChannel.Startup.Virtual
open X86.Machine.Bindings.PhysicalAccess
open Harness.Proofs.KernelSupport.PagingFixture (platform)
variable {a : Home} {live : Present} {m : Slot a live}
  {s t u : Cpu a live} {img : ByteArray} {i j n : Nat} {x v : Word} {b : Bytes}

def prepared (a : Home) (img : ByteArray) (seed : Ram) : Ram :=
  place a (place a (place a (place a seed Startup.entry (program img))
    roBase (constants img)) keyBase blank) stackPage pageData

def regs : Registers :=
  #v[0,0,0,0,bootSP,0,0,0,0,0,0,0,0,0,0,0]

def start (a : Home) (img : ByteArray) (seed : Ram) : Cpu a pages :=
  Virtual.initial a pages (prepared a img seed) regs Startup.entry

structure Contains (img : ByteArray) (m : Slot a pages) : Prop where
  code : Resident m Startup.entry (program img)
  constants : Resident m roBase (Slot3.constants img)
  zero : Resident m keyBase blank
  stack : Resident m stackPage pageData

theorem installed (a : Home) (seed : Ram) (f : ImageFile img) :
    Contains img (start a img seed).external := by
  have code := f.span
  have ro := roSpan img
  have next : Startup.entry.toNat + (program img).length ≤ roBase.toNat := by
    rw [codeLen,f.size]; decide
  have limit : roBase.toNat + (constants img).length ≤ keyBase.toNat := by
    rw [constLen]; decide
  have last : keyBase.toNat + blank.length ≤ stackPage.toNat := by
    rw [blankLen]; decide
  refine ⟨install_preserves ?_,install_preserves ?_,install_preserves ?_,
    install_preserves (placed_bytes pageSpan a _)⟩
  · exact place_after pageSpan code (.inr (by omega)) (place_after blankSpan code
      (.inr (by omega)) (place_after ro code (.inr next) (placed_bytes code a _)))
  · exact place_after pageSpan ro (.inr (by omega))
      (place_after blankSpan ro (.inr limit) (placed_bytes ro a _))
  · exact place_after pageSpan blankSpan (.inr last) (placed_bytes blankSpan a _)

theorem Contains.space {z : Cpu a pages} (h : Contains img z.external) : Arena z := by
  intro v n ok
  rcases ok with g|k
  · have hi : v.toNat+n ≤ keyBase.toNat+blank.length := by rw [blankLen]; exact g.2
    exact perms (usable blankSpan h.zero g.1 hi) (Nat.le_trans g.2 (by decide))
  · have hi : v.toNat+n ≤ stackPage.toNat+pageData.length := by rw [pageLen]; exact k.2
    exact perms (usable pageSpan h.stack k.1 hi) (Nat.le_trans k.2 (by decide))

theorem Contains.mapped {z : Cpu a pages} (h : Contains img z.external) (f : ImageFile img) :
    Mapped img z := by
  intro i hi
  have base := f.1.file.image.2.2.2.2.1
  have bound : i < (program img).length := by rwa [codeLen]
  have found := h.code i bound
  simp only [Slot3.program,List.getElem_ofFn] at found
  dsimp only
  rw [base]
  refine ⟨?_,found⟩
  change (bump Startup.entry i).toNat < ceiling
  rw [advanced f.span (by omega)]
  rw [f.size] at hi
  change 0x100000000 + i < 0x104000000
  omega

theorem loaded (a : Home) (seed : Ram) (h : ImageFile img) :
    Binary.Loaded img (start a img seed) := by
  have all := installed a seed h
  exact ⟨h.1,all.mapped h,Virtual.wide _ _,initial_ready ..,rfl,by kernel_rfl,all.space⟩

end JobChannel.Broker.Linked.Binary.Slot3
