import Kernel.Proofs.WordCompareSlot

namespace Kernel.Proofs.Direct.WordCompare.Elf
open X86 X86.Machine X86Proofs Kernel.Spec
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

theorem ip205fd4 : Site 0x205fd4 (Form.jcc32 5 0x1be) :=
  ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip205fe2 : Site 0x205fe2 (Form.jcc32 5 0x1b0) :=
  ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip205ff0 : Site 0x205ff0 (Form.jcc32 5 0x1a2) :=
  ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

def Valid (m : Ram) : Prop :=
  memLoad m 0x629590 16 = 2 ∧ memLoad m 0x629592 16 = 0x3e ∧ memLoad m 0x6295b6 16 = 0x38

def steps (m : Ram) : Nat :=
  if memLoad m 0x629590 16 = 2 then (if memLoad m 0x629592 16 = 0x3e then 6 else 4) else 2

structure Post (x y : View) : Prop where
  pc : y.pc = 0x205ff6 ∨ y.pc = 0x206198
  success : y.pc = 0x205ff6 ↔ Valid x.ram
  regs : y.regs = x.regs
  ram : y.ram = x.ram

variable {x : View}

theorem pair {pc branch : Addr} {d jump : BitVec 32} {v : BitVec 8}
    (cmp : Site pc (imm8 (.rip d) v)) (jne : Site branch (Form.jcc32 5 jump))
    (a fall : Addr) (value : BitVec 16)
    (hd : pc + 8 + d.signExtend 64 = a) (hf : pc + 8 = branch) (hv : v.signExtend 16 = value)
    (target : branch + 6 + jump.signExtend 64 = 0x206198) (next : branch + 6 = fall)
    (safe : Inside Inputs a 2) (ip : x.pc = pc) :
    Cert 2 x (fun y => y.pc = (if memLoad x.ram a 16 = value then fall else 0x206198) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  refine rip cmp a branch value hd hf hv ip safe ?_
  refine Cert.jcc32 jne 0x206198 fall target next (by decide) rfl ?_
  refine .done ⟨?_,rfl,rfl⟩
  simp only [condHolds_5,StatusFlags.ofRFLAGS_store,cmpSpec_ZF]
  by_cases h : memLoad x.ram a 16 = value
  · simp [h]
  · simp [beq_eq_false_iff_ne.mpr h,h]

theorem run (ip : x.pc = 0x205fcc) : Cert (steps x.ram) x (Post x) := by
  have len : steps x.ram = 2 + (if memLoad x.ram 0x629590 16 = 2 then
      2 + (if memLoad x.ram 0x629592 16 = 0x3e then 2 else 0) else 0) := by
    unfold steps
    split <;> first | rfl | split <;> rfl
  rw [len]
  refine (pair ip205fcc ip205fd4 0x629590 0x205fda 2 (by decide +kernel) rfl rfl
    (by decide +kernel) rfl (by direct_bounds) ip).bind ?_
  rintro y ⟨yp,yr,ym⟩
  by_cases ty : memLoad x.ram 0x629590 16 = 2
  · rw [ite_eq_left ty] at yp ⊢
    refine (pair ip205fda ip205fe2 0x629592 0x205fe8 0x3e (by decide +kernel) rfl rfl
      (by decide +kernel) rfl (by direct_bounds) yp).bind ?_
    rintro z ⟨zp,zr,zm⟩
    rw [ym] at zp
    by_cases mach : memLoad x.ram 0x629592 16 = 0x3e
    · rw [ite_eq_left mach] at zp ⊢
      refine (pair ip205fe8 ip205ff0 0x6295b6 0x205ff6 0x38 (by decide +kernel) rfl rfl
        (by decide +kernel) rfl (by direct_bounds) zp).weaken ?_
      rintro t ⟨tp,tr,tm⟩
      rw [zm,ym] at tp
      refine ⟨?_,?_,tr.trans (zr.trans yr),tm.trans (zm.trans ym)⟩
      · rw [tp]; split <;> simp
      · rw [tp]
        by_cases size : memLoad x.ram 0x6295b6 16 = 0x38
        · rw [ite_eq_left size]
          exact iff_of_true rfl ⟨ty,mach,size⟩
        · rw [ite_eq_right size]
          exact iff_of_false (by decide) (fun h => size h.2.2)
    · rw [ite_eq_right mach] at zp ⊢
      exact .done ⟨.inr zp,by rw [zp]; exact iff_of_false (by decide) (fun h => mach h.2.1),zr.trans yr,zm.trans ym⟩
  · rw [ite_eq_right ty] at yp ⊢
    exact .done ⟨.inr yp,by rw [yp]; exact iff_of_false (by decide) (fun h => ty h.1),yr,ym⟩

theorem accepted (ip : x.pc = 0x205fcc) (h : Valid x.ram) :
    Cert 6 x (fun y => y.pc = 0x205ff6 ∧ y.regs = x.regs ∧ y.ram = x.ram) := by
  have len : steps x.ram = 6 := by rw [steps,ite_eq_left h.1,ite_eq_left h.2.1]
  rw [← len]
  exact (run ip).weaken fun _ r => ⟨r.success.mpr h,r.regs,r.ram⟩

end Kernel.Proofs.Direct.WordCompare.Elf

namespace Kernel.Proofs.Direct.SlotModel
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
slot_rule WordCompare.Elf.ip205fd4
slot_rule WordCompare.Elf.ip205fe2
slot_rule WordCompare.Elf.ip205ff0
slot_rule WordCompare.Elf.pair
slot_rule WordCompare.Elf.run
slot_rule WordCompare.Elf.accepted

end Kernel.Proofs.Direct.SlotModel
