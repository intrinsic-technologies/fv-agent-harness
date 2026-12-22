import Kernel.Proofs.UserMapRunPte

namespace Kernel.Proofs.Direct.UserMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable SlotMap
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def largeIndex (va : Addr) := (va.toNat - hugeVaBase) / hugePageSize

def largeDir (va : Addr) := largeIndex va / 512

def largeIdx (va : Addr) : Fin 512 := ⟨largeIndex va % 512,Nat.mod_lt _ (by decide)⟩

def pde (s : Fin 16) (va : Addr) := cell s (35+largeDir va) (largeIdx va)

def largeBase (s : Fin 16) (va : Addr) := base2M s (largeDir va) (largeIdx va)

def Large (s : Fin 16) (va : Addr) : Prop :=
  hugeVaBase ≤ va.toNat ∧ largeIndex va < UserImage.hugePages s

instance (s va) : Decidable (Large s va) := by unfold Large; infer_instance

def translatePA (m : Ram) (s : Fin 16) (va : Addr) : Addr :=
  if Small va then
    if memLoad m (pte s va) 64 = 0 then 0 else c6iMetalLayout.slotBase s + (va-0x100000000)
  else if Large s va then
    if memLoad m (pde s va) 64 = 0 then 0 else
      largeBase s va + bump (va.toNat % hugePageSize)
  else 0

def smallTail (m : Ram) (s : Fin 16) (va : Addr) :=
  13 + (3 + if memLoad m (pte s va) 64 = 0 then 3 else 13)

def largeTail (m : Ram) (s : Fin 16) (va : Addr) :=
  3 + if va.toNat < hugeVaBase then 3 else
    5 + (7 + if largeIndex va < UserImage.hugePages s then
      12 + (if memLoad m (pde s va) 64 = 0 then 3 else 17)
    else 3)

def translateCost (m : Ram) (s : Fin 16) (va : Addr) :=
  9 + if Small va then smallTail m s va else largeTail m s va

structure Translated (s : Fin 16) (va stack ret : Addr) (x y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = stack+8
  result : y.regs[0] = translatePA x.ram s va
  regs : KeepsRegs [0,1,2,4,6,7,8,9] x.regs y.regs
  frame : Frame (offStack stack) x.ram y.ram

variable {s : Fin 16} {m n : Ram} {va sp ret : Addr} {x y z : View}

theorem Large.dir_lt (h : Large s va) : largeDir va < 32 := by
  have := UserImage.hugePages_bound s
  have := h.2
  unfold largeDir
  omega

theorem Large.fit (h : Large s va) :
    offset2M (largeDir va) (largeIdx va) + hugePageSize ≤ hugeBytes s := by
  have eq : largeDir va * 512 + (largeIdx va).val = largeIndex va := by
    simp only [largeDir,largeIdx]
    omega
  rw [offset2M,eq]
  exact (UserImage.hugePages_fit s _).mp h.2

theorem Large.pde_area (h : Large s va) : Inside (SlotInit.pages s) (pde s va) 8 :=
  SlotInit.cell_inside s (p := 35+largeDir va) (by have := h.dir_lt; omega) (largeIdx va)

theorem Large.pde_input (h : Large s va) : Inside Inputs (pde s va) 8 :=
  (SlotInit.cell_valid s (p := 35+largeDir va)
    (by have := h.dir_lt; omega) (largeIdx va)).mono fun _ => .inl

theorem Large.not_small (h : Large s va) : ¬ Small va := by
  have : 0x200000000 ≤ va.toNat := h.1
  unfold Small
  omega

theorem Mapped.read (h : Mapped m s va) :
    memLoad m (pte s va) 64 = frameBase s va ||| 0x67 := WordAt.read h

theorem Mapped.present (h : Mapped m s va) : memLoad m (pte s va) 64 ≠ 0 := by
  rw [h.read]
  bv_kernel

theorem Mapped.translate (h : Mapped m s va) (small : Small va) :
    translatePA m s va = c6iMetalLayout.slotBase s + (va-0x100000000) := by
  rw [translatePA,ite_eq_left small,ite_eq_right h.present]

theorem Mapped.startup (h : Mapped m 0 0x103ef0000) :
    translatePA m 0 0x103ef0000 = privatePage.base := by
  exact (h.translate (by decide)).trans privatePage_layout.1.symm

theorem translate_frame (va : Addr) (f : Frame (SlotInit.pages s) m n) :
    translatePA n s va = translatePA m s va ∧ translateCost n s va = translateCost m s va := by
  unfold translatePA translateCost
  by_cases small : Small va
  · simp [small,smallTail,f.load (n := 64) (small.pte_area s)]
  simp only [ite_eq_right small]
  unfold largeTail
  by_cases early : va.toNat < hugeVaBase
  · have miss : ¬ Large s va := fun h => Nat.not_lt_of_le h.1 early
    simp [miss,early]
  by_cases fits : largeIndex va < UserImage.hugePages s
  · have h : Large s va := ⟨by omega,fits⟩
    simp [f.load (n := 64) h.pde_area]
  · have miss : ¬ Large s va := fun h => fits h.2
    simp [miss,fits]

theorem Wrapped.finish (h : VaCaller s va sp ret x) (w : Wrapped s va sp ret x y)
    (r : Translated s va sp ret y z) : Translated s va sp ret x z :=
  ⟨r.pc,r.sp,r.result.trans (translate_frame va (w.frame.mono h.pages)).1,
   (w.regs.mono (by simp)).trans r.regs,w.frame.trans r.frame⟩

theorem Translated.mapped (r : Translated s va sp ret x y) (h : Mapped x.ram s va)
    (small : Small va) : y.regs[0] = c6iMetalLayout.slotBase s + (va-0x100000000) :=
  r.result.trans (h.translate small)

theorem Translated.startup (r : Translated 0 0x103ef0000 sp ret x y)
    (h : Mapped x.ram 0 0x103ef0000) : y.regs[0] = privatePage.base :=
  r.result.trans h.startup

end Kernel.Proofs.Direct.UserMap
