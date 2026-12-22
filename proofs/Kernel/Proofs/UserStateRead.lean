import Kernel.Proofs.UserStateRegion
import Kernel.Proofs.UserStateCore

namespace Kernel.Proofs.Direct.UserState
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.PageTable
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open Kernel.Spec.Execution

structure Focus (s : Fin 16) (m : Ram) : Prop where
  boot : BootPT.Ready m
  devices : UcWalk.Slots m
  tree : Tree m s
  installed : Descriptors.Installed m

variable {s : Fin 16} {m n : Ram} {b : PlatformState} {e : PlatformEnv} {w : InitialWorld}

theorem Image.focus (h : Image m) (s : Fin 16) : Focus s m :=
  ⟨h.boot,h.devices,h.slots s,h.installed⟩

theorem OnSlot.focus (h : OnSlot s b) : Focus s b.cpu.external := h.image.focus s

theorem slot_frame (hf : Frame (Reads s) m n) : Frame (c6iMetalLayout.slotTables s).contains m n :=
  hf.mono fun _ hp => .inr (.inl (PageReads.slot hp))

theorem Focus.frame (h : Focus s m) (hf : Frame (Reads s) m n) : Focus s n :=
  ⟨h.boot.keep (hf.mono fun _ hp => .inr (.inl (.shared s hp))),
    BootPT.slots_keep h.devices (hf.mono fun _ hp => .inr (.inl (.mmio s hp))),
    h.tree.frame ((slot_frame hf).mono fun _ hp => hp.bounds),
    h.installed.descriptor_frame (hf.mono fun _ hp => .inr (.inr hp))⟩

theorem Focus.walk_frame (h : Focus s m) (hf : Frame (Reads s) m n) (i j k l : Fin 512) :
    walkUserIndices n (c6iMetalLayout.slotPml4 s) i j k l =
      walkUserIndices m (c6iMetalLayout.slotPml4 s) i j k l :=
  h.tree.holds.walk_frame (slot_frame hf) i j k l

theorem Focus.va_frame (h : Focus s m) (hf : Frame (Reads s) m n) (va : Nat) :
    walkUserVa n (c6iMetalLayout.slotPml4 s) va = walkUserVa m (c6iMetalLayout.slotPml4 s) va := by
  unfold walkUserVa
  exact h.walk_frame hf _ _ _ _

theorem Focus.supervisor (h : Focus s m) : SlotSupervisor.Branch m s := h.tree.supervisor

end Kernel.Proofs.Direct.UserState
