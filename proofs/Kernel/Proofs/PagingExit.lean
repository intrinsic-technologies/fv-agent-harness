import Kernel.Proofs.PagingCycle

namespace Kernel.Proofs.Direct.Paging
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

variable {x y : View}

def intact (a : Addr) := outside 16 a ∧ ¬ Window 0x123ffc0 32 a ∧ ¬ BootPT.ucUsed a

structure Tables (m : Ram) : Prop where
  boot : BootPT.Ready m
  devices : UcWalk.Slots m
  slots : ∀ s, SlotInit.Installed s m

theorem Tables.frame {m n : Ram} (h : Tables m) (f : Frame BootPT.area m n) : Tables n := by
  refine ⟨h.boot.frame f,h.devices.frame f,fun s => (h.slots s).frame (f.mono ?_)⟩
  intro p hp
  have a := (BootPT.slot_bounds s).1
  have b := (BootPT.slot_bounds s).2
  unfold SlotInit.pages Window at hp
  unfold BootPT.area
  change (c6iMetalLayout.slotPml4 s).toNat + 0x48000 ≤ _ at b
  omega

structure Post (x y : View) : Prop where
  pc : y.pc = 0x208025
  sp : y.regs[4] = 0x123ffe0
  bx : y.regs[3] = x.regs[3]
  bp : y.regs[5] = x.regs[5]
  keep : upper x.regs y.regs
  flags : y.flags = (addSpec 0x123ffc0#64 8#64).2.store x.flags
  tables : Tables y.ram
  frame : Frame intact x.ram y.ram

theorem Loop.frame_all (h : Loop x 16 y) : Frame intact x.ram y.ram := by
  have f : Frame (fun p => ¬ Window 0x123ffc0 32 p) x.ram (saved x) := by
    direct_frame [saved]
  exact (f.mono (fun _ a => a.2.1)).trans
    (((install_frame _).mono fun _ a => a.2.2).trans (h.frame.mono fun _ a => a.1))

theorem Loop.tables (h : Loop x 16 y) (c : Caller x) : Tables y.ram := by
  refine ⟨c.boot.keep (h.frame_all.mono ?_),
    BootPT.slots_keep (installed _) (h.frame.mono ?_),fun s => h.data s s.isLt⟩
  · intro a hp
    have hi := hp.area
    unfold BootPT.area at hi
    exact ⟨⟨by unfold Window; omega,
      fun s _ ha => (BootPT.slot_disjoint s ha.bounds).1 hp⟩,
      by unfold Window; omega,fun q => q.not_used hp⟩
  · intro a hp
    have := hp.bounds
    exact ⟨by unfold Window; omega,
      fun s _ ha => (BootPT.slot_disjoint s ha.bounds).2 hp⟩

theorem Loop.stack (h : Loop x 16 y) : Frame (Window 0x123ffc0 32) (saved x) y.ram := by
  refine Frame.trans ((install_frame _).mono ?_) (h.frame.mono ?_)
  · intro a hp q
    have := q.bounds
    unfold Window at hp; omega
  · intro a hp
    unfold Window at hp
    refine ⟨by unfold Window; omega,?_⟩
    intro s _ p
    have := (BootPT.slot_bounds s).1
    unfold SlotInit.pages Window at p
    omega

theorem restore (h : Loop x 16 y) (c : Caller x) : Cert 4 y (Post x) := by
  have area : Inside (Window 0x123ffc0 32) 0x123ffc0 32 :=
    ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩
  have ret : memLoad y.ram 0x123ffd8#64 64 = 0x208025#64 := by
    rw [h.stack.load (a := 0x123ffd8#64) (n := 64) (area.sub 24 8 (by decide))]
    direct_readback [saved]
  have bx : memLoad y.ram 0x123ffc8#64 64 = x.regs[3] := by
    rw [h.stack.load (a := 0x123ffc8#64) (n := 64) (area.sub 8 8 (by decide))]
    direct_readback [saved]
  have bp : memLoad y.ram 0x123ffd0#64 64 = x.regs[5] := by
    rw [h.stack.load (a := 0x123ffd0#64) (n := 64) (area.sub 16 8 (by decide))]
    direct_readback [saved]
  have pc : y.pc = 0x2089ce := h.pc
  apply Cert.atPc pc
  paging_exit [h.sp,Form.add_value,ret]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,h.keep.trans ?_,?_,h.tables c,h.frame_all⟩
  · simp [h.sp,Form.add_value]
  · simp [h.sp,Form.add_value,bx]
  · simp [h.sp,Form.add_value,bp]
  · paging_keeps
  · obtain ⟨_,he⟩ := h.flags
    simp only [h.sp,he,Form.overwrite]
    rfl

def cost : Nat := (16+(15+18))+ (slotCost*16+4)

theorem run (c : Caller x) : Cert cost x (Post x) :=
  (prepare c).bind fun _ p =>
    (slots c p).bind fun _ loop => restore loop c

end Kernel.Proofs.Direct.Paging
