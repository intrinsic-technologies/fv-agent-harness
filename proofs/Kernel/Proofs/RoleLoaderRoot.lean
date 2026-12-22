import Kernel.Proofs.RoleLoaderPublish
import Kernel.Proofs.RoleLoaderSlot
import Kernel.Proofs.RoleLoaderDirectory

namespace Kernel.Proofs.Direct.RoleLoader
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip200e60 : Site 0x200e60 (PrepCert.Form.move32X 0x44 0xf7) :=
  ⟨PrepCert.Form.move32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

structure RootCall (r : Role) (x y : View) : Prop where
  pc : y.pc = 0x2050b0
  sp : y.regs[4] = 0x123ff58
  arg : y.regs[7] = bump r.slot.val
  bx : y.regs[3] = proc r.slot
  offset : y.regs[15] = bump (912*r.slot.val)
  mem : y.ram = memStore x.ram 0x123ff58 0x200e68#64

def RootKeep (r : Role) (p : Addr) :=
  ¬ Window ((proc r.slot).toNat+728) 8 p ∧ ¬ Window 0x123ff50 16 p

structure Rooted (r : Role) (x z : View) : Prop where
  pc : z.pc = 0x200e6f
  sp : z.regs[4] = 0x123ff60
  bx : z.regs[3] = proc r.slot
  offset : z.regs[15] = bump (912*r.slot.val)
  root : memLoad z.ram (proc r.slot + 728) 64 = c6iMetalLayout.slotPml4 r.slot
  frame : Frame (RootKeep r) x.ram z.ram

variable {r : Role} {x y z t : View} {m n : Ram}

theorem root_call (pc : x.pc = 0x200e60) (sp : x.regs[4] = 0x123ff60) (h : InitRegs r x) :
    Cert 2 x (RootCall r x) := by
  have push : x.regs[4]-8#64 = 0x123ff58#64 := by rw [sp]; decide
  apply Cert.atPc pc
  reg_step ip200e60 with [PrepCert.Form.move32X]
  loader_root_call [push]
  rw [push]
  apply Cert.done
  refine ⟨rfl,by simp,?_,?_,?_,rfl⟩
  · simpa [h.slot] using pipe_cast r.slot (by decide)
  · simpa using h.bx
  · simpa using h.offset

theorem RootCall.frame (c : RootCall r x y) :
    Frame (fun p => ¬ Window 0x123ff58 8 p) x.ram y.ram := by
  rw [c.mem]
  exact Frame.afterWrite _ _ _ (Frame.refl _) (by decide) fun _ hp l u => hp ⟨l,u⟩

theorem put_root (pc : z.pc = 0x200e68) (off : z.regs[15] = bump (912*r.slot.val))
    (root : z.regs[0] = c6iMetalLayout.slotPml4 r.slot) :
    Cert 1 z (fun t => t.pc = 0x200e6f ∧ t.regs = z.regs ∧
      t.ram = memStore z.ram (proc r.slot + 728) (c6iMetalLayout.slotPml4 r.slot)) := by
  apply Cert.atPc pc
  wide_step ip200e68
  · rw [off,field728]; exact (proc_inside _).sub 728 8 (by decide)
  rw [off,field728,root]
  exact .done ⟨rfl,rfl,rfl⟩

theorem root_frame (c : RootCall r x y) (s : SlotResult r.slot y z) :
    Frame (RootKeep r) x.ram
      (memStore z.ram (proc r.slot + 728) (c6iMetalLayout.slotPml4 r.slot)) := by
  have := proc_nat r.slot
  have addr : (proc r.slot + 728).toNat = (proc r.slot).toNat + 728 := addr_sum _ 728 (by omega)
  refine Frame.afterWrite _ _ _
    ((c.frame.mono ?_).trans (s.frame.mono ?_)) (by omega) ?_
  · intro p hp; have := hp.2; unfold Window at this ⊢; omega
  · intro p hp; have := hp.2; unfold Window at this ⊢; omega
  · intro p hp lo hi; exact hp.1 ⟨by omega,by omega⟩

theorem install_root (pc : x.pc = 0x200e60) (sp : x.regs[4] = 0x123ff60)
    (h : InitRegs r x) (layout : UserMap.LayoutWords x.ram) : Cert 9 x (Rooted r x) := by
  refine (root_call pc sp h).bind (m := 7) fun y c => ?_
  have ret : memLoad y.ram 0x123ff58 64 = 0x200e68 := by rw [c.mem,word64_at]; rfl
  have live : UserMap.LayoutWords y.ram := by
    refine layout.frame (c.frame.mono ?_)
    intro p hp; unfold UserMap.layoutArea Window at hp; unfold Window; omega
  refine (slot_pml4 c.pc c.sp c.arg ret live).bind (m := 1) fun z s => ?_
  have off := (s.regs 15 (by decide) (by decide)).trans c.offset
  apply (put_root (r := r) s.pc off s.root).weaken
  rintro t ⟨endPc,regs,mem⟩
  refine ⟨endPc,by rw [regs,s.sp],?_,by rw [regs,off],?_,?_⟩
  · rw [regs]; exact (s.regs 3 (by decide) (by decide)).trans c.bx
  · rw [mem,word64_at]
  · rw [mem]; exact root_frame c s

structure FxArgs (r : Role) (x y : View) : Prop where
  pc : y.pc = 0x200e91
  sp : y.regs[4] = 0x123ff68
  dst : y.regs[7] = proc r.slot
  src : y.regs[6] = 0x20c040
  len : y.regs[2] = bump 512
  mem : y.ram = memStore (rootRef x.ram) (proc r.slot + 724) 0#32

theorem prepare_fx (h : Rooted r x y) : Cert 6 y (FxArgs r y) := by
  refine (root_ref h.pc).bind (m := 5) fun z inc => ?_
  have off : z.regs[15] = bump (912*r.slot.val) := by rw [inc.2.1,h.offset]
  apply Cert.atPc inc.1
  extra_step ip200e75 with [off,field724]
  · exact (proc_inside _).sub 724 4 (by decide)
  direct_step ip200e80
  direct_step ip200e85
  direct_step ip200e8a
  direct_step ip200e8d
  rw [inc.2.2]
  apply Cert.done
  exact ⟨rfl,by simp [inc.2.1,h.sp]; decide,by simp [inc.2.1,h.bx],by simp,by simp [bump],rfl⟩

theorem FxArgs.cwdFrame (h : FxArgs r x y) :
    Frame (fun p => ¬ Window ((proc r.slot).toNat+724) 4 p) (rootRef x.ram) y.ram := by
  rw [h.mem]
  have := proc_nat r.slot
  have addr : (proc r.slot + 724).toNat = (proc r.slot).toNat + 724 := addr_sum _ 724 (by omega)
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
  intro p hp lo hi; exact hp ⟨by omega,by omega⟩

theorem FxArgs.frame (h : FxArgs r x y) :
    Frame (fun p => ¬ Window 0x222b00 4 p ∧ ¬ Window ((proc r.slot).toNat+724) 4 p)
      x.ram y.ram :=
  Frame.trans (m' := rootRef x.ram)
    (Frame.afterWrite _ _ _ (Frame.refl _) (by decide) fun _ hp l u => hp.1 ⟨l,u⟩)
    (h.cwdFrame.mono fun _ hp => hp.2)

end Kernel.Proofs.Direct.RoleLoader
