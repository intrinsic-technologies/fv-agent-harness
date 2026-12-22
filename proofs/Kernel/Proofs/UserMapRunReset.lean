import Kernel.Proofs.UserMapRunEntry

namespace Kernel.Proofs.Direct.UserMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees SlotMap
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

theorem ip205684 : Site 0x205684 (Form.storeImm 0x48 (.base 7 (.d32 0x2f8)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

def countAddr (s : Fin 16) := Transport.proc KernelLinkMap.pinned s + 0x2f8#64

theorem count_nat : ∀ s : Fin 16, (countAddr s).toNat = 0x20d210 + 912*s.val + 0x2f8 :=
  by decide +kernel

theorem count_workspace (s : Fin 16) : Inside Workspace (countAddr s) 8 := by
  have := count_nat s
  exact ⟨by omega,by omega,fun p lo hi => by unfold Workspace; omega⟩

def outsideReset (s : Fin 16) (bp p : Addr) :=
  ¬ Window bp.toNat 8 p ∧ ¬ leaves s p ∧ ¬ Window (countAddr s).toNat 8 p

def Head (s : Fin 16) (m : Ram) :=
  ∀ p, p < 3 → ∀ j, WordAt m (cell s p j) (initialWord s 0x1a02023 SlotInit.shared p j)

structure Reset (s : Fin 16) (bp : Addr) (x y : View) : Prop where
  pc : y.pc = 0x20568f
  slot : y.regs[0] = bump s.val
  sp : y.regs[4] = bp
  regs : KeepsRegs [0,1,2,4,5,6,8] x.regs y.regs
  saved : WordAt y.ram bp x.regs[5]
  count : WordAt y.ram (countAddr s) 0
  installed : Head s x.ram → SlotInit.Installed s y.ram
  frame : Frame (outsideReset s bp) x.ram y.ram

variable {s : Fin 16} {bp : Addr} {x y z : View}

theorem reset (h : UnmapEntry s bp x) (e : UnmapEntered s bp x y) (c : Cleared s y z) :
    Cert 1 z (Reset s bp x) := by
  have arg : z.regs[7] = Transport.proc KernelLinkMap.pinned s :=
    (c.regs 7 (by decide) (by decide)).trans ((e.regs 7 (by decide) (by decide)).trans h.proc)
  have pc : z.pc = 0x205684 := c.pc
  have keep : KeepsRegs [0,1,2,4,5,6,8] x.regs z.regs :=
    e.regs.trans (c.regs.mono (by simp))
  have stack := h.hi
  have lower := h.lo
  have leaf := (SlotInit.bounds s 3 (by decide)).1
  have cnt := count_nat s
  have tables := (BootPT.slot_bounds s).1
  have saved : WordAt z.ram bp x.regs[5] := by
    have word : WordAt y.ram bp x.regs[5] := by rw [e.saved]; exact WordAt.write _ _ _
    refine word.frame c.outside fun k hk => ?_
    unfold leaves Window
    rw [addr_sum _ _ (by omega)]
    omega
  apply Cert.atPc pc
  direct_step ip205684
  · rw [arg]; exact count_workspace s
  apply Cert.done
  simp only [arg]
  refine ⟨rfl,(c.regs 0 (by decide) (by decide)).trans e.slot,
    (c.regs 4 (by decide) (by decide)).trans e.sp,keep,
    saved.past (countAddr s) 0 (by unfold Separate; omega),WordAt.write _ _ _,?_,?_⟩
  · intro head
    have f : Head s y.ram := by
      intro p hp j
      rw [e.saved]
      apply (head p hp j).past
      have pos := cell_geometry s (show p < 67 by omega) j
      unfold Separate
      omega
    apply (c.installed f).frame
    refine Frame.afterWrite _ (countAddr s) 0#64 (Frame.refl _) (by omega) ?_
    intro p hp lo hi
    unfold SlotInit.pages Window at hp
    omega
  · refine Frame.afterWrite _ (countAddr s) 0#64 ?_ (by omega) (fun _ hp lo hi => hp.2.2 ⟨lo,hi⟩)
    refine Frame.trans ?_ (c.outside.mono fun _ hp => hp.2.1)
    rw [e.saved]
    exact Frame.afterWrite _ bp x.regs[5] (Frame.refl _) (by omega) fun _ hp lo hi => hp.1 ⟨lo,hi⟩

theorem unmap_reset (h : UnmapEntry s bp x) : Cert 131092 x (Reset s bp x) :=
  (unmap_to_count h).bind (m := 1) fun _ ⟨_,e,c⟩ => reset h e c

end Kernel.Proofs.Direct.UserMap
