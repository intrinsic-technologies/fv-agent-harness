import Harness.Proofs.ProcessCoreImage
import Harness.Proofs.ControllerSlotProjection

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ProcessCore
open X86.Machine Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable
open Kernel.Spec.Guarantees.ProcessView
open Harness.Proofs.KernelSupport.LifterPaging
open JobChannel.Startup JobChannel.Controller JobChannel.CoreTransfer
open JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
variable {img : ByteArray} {ed : Edition} {m : Ram} {v : BitVec 64}

def guest (m : Ram) : Core.CPU :=
  Virtual.initial Core.home Slot2.pages m Slot3.regs Startup.entry

theorem unique_physical {i : Fin 16} {va : Nat} {a b : BitVec 64} {w w' : Bool}
    (one : userByteAddress m i va w a) (two : userByteAddress m i va w' b) : a = b := by
  unfold userByteAddress at one two
  split at one
  · rename_i h
    rw [h] at two
    exact one.2.2.2.2.trans two.2.2.2.2.symm
  · rename_i h
    rw [h] at two
    exact one.2.2.2.trans two.2.2.2.symm
  · contradiction

theorem physical_address (f : Controller.Layout img ed) (win : InitialWindow m 2 img)
    (hit : Window.IsMapped Slot2.pages v.toNat) :
    userByteAddress m 2 v.toNat true (Window.base Core.home v.toNat) ∧
      (PhysicalMemory.read m (Window.base Core.home v.toNat)).isSome := by
  have lo := hit.1
  have hi := hit.2.1
  have backed := win.resident (v.toNat - Window.startVA) (by unfold Window.extent at hi; omega)
    ((present_iff f _).mpr hit.2.2)
  have eq : Kernel.Spec.Elf.USER_VA_BASE + (v.toNat - Window.startVA) = v.toNat :=
    Nat.add_sub_of_le lo
  have pos : c6iMetalLayout.slotBase 2 + BitVec.ofNat 64 (v.toNat-Window.startVA) =
      Window.base Core.home v.toNat := by
    unfold Window.base RingThree.word
    rw [BitVec.ofNat_add]
    rfl
  dsimp only at backed
  rw [eq,pos] at backed
  exact backed

theorem guest_read (m : Ram) (hit : Window.IsMapped Slot2.pages v.toNat) :
    PhysicalMemory.read (guest m).external v =
      PhysicalMemory.read m (Window.base Core.home v.toNat) := by
  change PhysicalMemory.read (Window.virtual Core.home Slot2.pages (Virtual.install _ _ m)) v = _
  rw [Virtual.install_read,mapped_read _
    (Window.translates.mpr ⟨hit,(rfl : _ = Window.base Core.home v.toNat)⟩)]
  rfl

theorem guest_usable (f : Controller.Layout img ed) (win : InitialWindow m 2 img)
    {n : Nat} (sp : Window.Span Slot2.pages v.toNat n) :
    Virtual.Usable (guest m).external v n := by
  refine ⟨sp,?_⟩
  intro j hj
  have hit : Window.IsMapped Slot2.pages (bump v j).toNat := by
    rw [Window.advanced sp (Nat.le_of_lt hj)]
    exact sp j hj
  change (PhysicalMemory.read (guest m).external (bump v j)).isSome
  rw [guest_read _ hit]
  exact (physical_address f win hit).2

theorem guest_resident (f : Controller.Layout img ed) (win : InitialWindow m 2 img)
    {xs : Bytes} (sp : Window.Span Slot2.pages v.toNat xs.length)
    (data : ∀ j (hj : j < xs.length), userMappedByte m (v.toNat+j) xs[j] 2) :
    Resident (guest m).external v xs := by
  intro j hj
  have pos := Window.advanced sp (Nat.le_of_lt hj)
  have hit : Window.IsMapped Slot2.pages (bump v j).toNat := by rw [pos]; exact sp j hj
  obtain ⟨_,_,pa,rd⟩ := data j hj
  rw [←pos] at pa
  rw [guest_read _ hit,unique_physical (physical_address f win hit).1 pa]
  exact rd

theorem guest_code {cfg : Harness.Config} (file : Controller.File img ed cfg)
    (win : InitialWindow m 2 img) (load : Loaded m 2 img) :
    Resident (guest m).external Startup.entry (Slot3.program img) := by
  apply guest_resident file.layout win (Slot2.codeSpan file)
  intro i hi
  have lt : i < 0xc54 := by rwa [Slot3.codeLen,file.size] at hi
  simp only [Slot3.program,List.getElem_ofFn]
  exact code_byte file.layout load i lt

theorem guest_constants (f : Controller.Layout img ed)
    (win : InitialWindow m 2 img) (load : Loaded m 2 img) :
    Resident (guest m).external initialAddr (Slot2.constants img ed) := by
  apply guest_resident f win (Slot2.roSpan img ed)
  intro i hi
  have lt : i < ed.roSize := by rwa [Slot2.roLen] at hi
  simp only [Slot2.constants,List.getElem_ofFn]
  exact constant_byte f load i lt

end JobChannel.HTTPS.Agent.ProcessCore
