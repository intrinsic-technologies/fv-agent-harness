import Kernel.Proofs.UserMapRunJmp
import Kernel.Proofs.UserMapRunMul32
import Kernel.Proofs.UserStateLeaf

namespace Kernel.Proofs.Direct.UserMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem ip2056b0 : Site 0x2056b0 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2056b1 : Site 0x2056b1 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2056b4 : Site 0x2056b4 (Form.imm32 0xb8 0x20d210) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2056b9 : Site 0x2056b9 (sub64 0x48 0xc7) :=
  ⟨sub64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip2056bc : Site 0x2056bc (Form.shr64 0x48 0xef 4) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2056c6 : Site 0x2056c6 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

structure Lookup (s : Fin 16) (va sp ret : Addr) (x : View) : Prop where
  arg : x.regs[6] = va
  rsp : x.regs[4] = sp
  lo : 0x1220008 ≤ sp.toNat
  hi : sp.toNat + 8 ≤ 0x123fff8
  fetch : memLoad x.ram sp 64 = ret
  target : ret.toNat < 2^30
  layout : LayoutWords x.ram
  tree : UserState.Tree x.ram s

structure VaCaller (s : Fin 16) (va sp ret : Addr) (x : View) : Prop extends Lookup s va sp ret x where
  pc : x.pc = 0x2056b0
  proc : x.regs[7] = Transport.proc KernelLinkMap.pinned s

structure TranslateCaller (s : Fin 16) (va sp ret : Addr) (x : View) : Prop
    extends Lookup s va sp ret x where
  pc : x.pc = 0x207b90
  index : x.regs[7].setWidth 32 = BitVec.ofNat 32 s.val

def offStack (sp p : Addr) := ¬ Window (sp-8#64).toNat 8 p

structure Wrapped (s : Fin 16) (va sp ret : Addr) (x y : View) : Prop
    extends TranslateCaller s va sp ret y where
  regs : KeepsRegs [0,7] x.regs y.regs
  frame : Frame (offStack sp) x.ram y.ram

variable {s : Fin 16} {va sp ret : Addr} {x y : View}

theorem Lookup.save (h : Lookup s va sp ret x) :
    (sp-8#64).toNat + 8 = sp.toNat := by
  have := h.lo
  rw [BitVec.toNat_sub_of_le (by apply BitVec.le_def.mpr; simp; omega)]
  simp; omega

theorem Lookup.stack (h : Lookup s va sp ret x) : Inside Workspace (sp-8#64) 8 := by
  have := h.lo
  have := h.hi
  have := h.save
  exact ⟨by omega,by omega,fun p lo hi => by unfold Workspace; omega⟩

theorem Lookup.retArea (h : Lookup s va sp ret x) : Inside (offStack sp) sp 8 := by
  have := h.lo
  have := h.hi
  have := h.save
  exact ⟨by omega,by omega,fun p lo hi => by unfold offStack Window; omega⟩

theorem Lookup.data (h : Lookup s va sp ret x) : ∀ p, layoutArea p → offStack sp p := by
  have := h.lo
  have := h.save
  intro p hp
  unfold layoutArea Window at hp
  unfold offStack Window
  omega

theorem Lookup.pages (h : Lookup s va sp ret x) : ∀ p, SlotInit.pages s p → offStack sp p := by
  have := h.hi
  have := h.save
  have := (BootPT.slot_bounds s).1
  intro p hp
  unfold SlotInit.pages Window at hp
  unfold offStack Window
  omega

theorem Lookup.afterSave (h : Lookup s va sp ret x)
    (arg : y.regs[6] = va) (rsp : y.regs[4] = sp)
    (f : Frame (offStack sp) x.ram y.ram) : Lookup s va sp ret y :=
  ⟨arg,rsp,h.lo,h.hi,(f.load h.retArea).trans h.fetch,h.target,
    h.layout.frame (f.mono h.data),h.tree.frame (f.mono h.pages)⟩

theorem Lookup.save_frame (h : Lookup s va sp ret x) :
    Frame (offStack sp) x.ram (memStore x.ram (sp-8#64) x.regs[5]) :=
  Frame.afterWrite _ _ _ (Frame.refl _) (by have := h.stack.1; omega) fun _ hp lo hi => hp ⟨lo,hi⟩

theorem va_wrapper (h : VaCaller s va sp ret x) : Cert 8 x (Wrapped s va sp ret x) := by
  have st := h.stack
  have inp : Inside Inputs (sp-8#64) 8 := st.mono fun _ => .inl
  apply Cert.atPc h.pc
  direct_step ip2056b0
  · rw [h.rsp]; exact st
  direct_step ip2056b1
  direct_step ip2056b4
  reg_step ip2056b9 with [h.rsp,h.proc,sub64,sub_value]
  reg_step ip2056bc with [h.rsp]
  reg_step ip2056c0 with [imul32Imm32,imul_value,proc_slot32]
  direct_step ip2056c6
  · exact inp
  direct_jump ip2056c7 to 0x207b90
  apply Cert.done
  refine ⟨⟨h.afterSave ?_ ?_ h.save_frame,rfl,?_⟩,?_,h.save_frame⟩
  · simpa using h.arg
  · simp [BitVec.sub_add_cancel]
  · simp [bump]
  · intro j hj free
    simp at free
    by_cases rbp : j = 5
    · subst j; simp [word64_at]
    by_cases rsp : j = 4
    · subst j; simp [h.rsp,BitVec.sub_add_cancel]
    simp (disch := omega)

end Kernel.Proofs.Direct.UserMap
