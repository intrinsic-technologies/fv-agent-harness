import Kernel.Proofs.FamilyPathsResolveDots

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def dotsCost (m : Ram) (a : Addr) : Nat :=
  if memLoad m a 8 ≠ 0x2e then 2
  else if memLoad m (a+1) 8 = 0 then 2+3
  else if memLoad m (a+1) 8 ≠ 0x2e then 2+(3+2)
  else 2+(3+(2+2))

variable {x : View}

theorem dots_cost (pc : x.pc = 0x2040d5) (name : NameBuf x.regs[3]) :
    Cert (dotsCost x.ram x.regs[3]) x (Dotted x) := by
  by_cases b0 : memLoad x.ram x.regs[3] 8 = 0x2e
  · by_cases b1 : memLoad x.ram (x.regs[3]+1) 8 = 0
    · rw [show dotsCost x.ram x.regs[3] = 2+3 by unfold dotsCost; simp only [b0,b1,ne_eq,not_true_eq_false,ite_true,ite_false]]
      refine (dot_first pc name).bind fun y h => ?_
      obtain ⟨ypc,regs,ram⟩ := h
      rw [ite_eq_left b0] at ypc
      have n' : NameBuf y.regs[3] := by rw [regs]; exact name
      refine (dot_second ypc n').weaken fun z h2 => ?_
      obtain ⟨zpc,_,keep,zram⟩ := h2
      refine ⟨?_,?_,?_⟩
      · rw [zpc,regs,ram,ite_eq_left b1,kind_dot b0 b1]
        rfl
      · intro l hl free
        rw [keep l hl free,regs]
      · rw [zram,ram]
    by_cases b1d : memLoad x.ram (x.regs[3]+1) 8 = 0x2e
    · by_cases b2 : memLoad x.ram (x.regs[3]+2) 8 = 0
      · rw [show dotsCost x.ram x.regs[3] = 2+(3+(2+2)) by unfold dotsCost; simp (config := {decide := true}) only [b0,b1d,ne_eq,ite_false]]
        refine (dot_first pc name).bind fun y h => ?_
        obtain ⟨ypc,regs,ram⟩ := h
        rw [ite_eq_left b0] at ypc
        have n' : NameBuf y.regs[3] := by rw [regs]; exact name
        refine (dot_second ypc n').bind fun z h2 => ?_
        obtain ⟨zpc,zax,keep,zram⟩ := h2
        rw [regs,ram,ite_eq_right b1] at zpc
        refine (dot_third zpc zax).bind fun t h3 => ?_
        obtain ⟨tpc,tkeep,tram⟩ := h3
        rw [regs,ram,ite_eq_left b1d] at tpc
        have n'' : NameBuf t.regs[3] := by
          rw [tkeep 3 (by decide) (by simp),keep 3 (by decide) (by simp),regs]; exact name
        refine (dot_fourth tpc n'').weaken fun u h4 => ?_
        obtain ⟨upc,uregs,uram⟩ := h4
        have r3 : t.regs[3] = x.regs[3] := by
          rw [tkeep 3 (by decide) (by simp),keep 3 (by decide) (by simp),regs]
        refine ⟨?_,?_,?_⟩
        · rw [upc,r3,tram,zram,ram,ite_eq_left b2,kind_dotdot b0 b1 b1d b2]
          rfl
        · intro l hl free
          rw [uregs,tkeep l hl (by simp),keep l hl free,regs]
        · rw [uram,tram,zram,ram]
      · rw [show dotsCost x.ram x.regs[3] = 2+(3+(2+2)) by unfold dotsCost; simp (config := {decide := true}) only [b0,b1d,ne_eq,ite_false]]
        refine (dot_first pc name).bind fun y h => ?_
        obtain ⟨ypc,regs,ram⟩ := h
        rw [ite_eq_left b0] at ypc
        have n' : NameBuf y.regs[3] := by rw [regs]; exact name
        refine (dot_second ypc n').bind fun z h2 => ?_
        obtain ⟨zpc,zax,keep,zram⟩ := h2
        rw [regs,ram,ite_eq_right b1] at zpc
        refine (dot_third zpc zax).bind fun t h3 => ?_
        obtain ⟨tpc,tkeep,tram⟩ := h3
        rw [regs,ram,ite_eq_left b1d] at tpc
        have n'' : NameBuf t.regs[3] := by
          rw [tkeep 3 (by decide) (by simp),keep 3 (by decide) (by simp),regs]; exact name
        refine (dot_fourth tpc n'').weaken fun u h4 => ?_
        obtain ⟨upc,uregs,uram⟩ := h4
        have r3 : t.regs[3] = x.regs[3] := by
          rw [tkeep 3 (by decide) (by simp),keep 3 (by decide) (by simp),regs]
        refine ⟨?_,?_,?_⟩
        · rw [upc,r3,tram,zram,ram,ite_eq_right b2,kind_third b0 b1 b1d b2]
          rfl
        · intro l hl free
          rw [uregs,tkeep l hl (by simp),keep l hl free,regs]
        · rw [uram,tram,zram,ram]
    · rw [show dotsCost x.ram x.regs[3] = 2+(3+2) by unfold dotsCost; simp only [b0,b1,b1d,ne_eq,not_true_eq_false,not_false_eq_true,ite_true,ite_false]]
      refine (dot_first pc name).bind fun y h => ?_
      obtain ⟨ypc,regs,ram⟩ := h
      rw [ite_eq_left b0] at ypc
      have n' : NameBuf y.regs[3] := by rw [regs]; exact name
      refine (dot_second ypc n').bind fun z h2 => ?_
      obtain ⟨zpc,zax,keep,zram⟩ := h2
      rw [regs,ram,ite_eq_right b1] at zpc
      refine (dot_third zpc zax).weaken fun t h3 => ?_
      obtain ⟨tpc,tkeep,tram⟩ := h3
      refine ⟨?_,?_,?_⟩
      · rw [tpc,regs,ram,ite_eq_right b1d,kind_second b0 b1 b1d]
        rfl
      · intro l hl free
        rw [tkeep l hl (by simp),keep l hl free,regs]
      · rw [tram,zram,ram]
  · rw [show dotsCost x.ram x.regs[3] = 2 by unfold dotsCost; simp only [b0,ne_eq,not_false_eq_true,ite_true]]
    refine (dot_first pc name).weaken fun y h => ?_
    obtain ⟨ypc,regs,ram⟩ := h
    refine ⟨?_,?_,?_⟩
    · rw [ypc,ite_eq_right b0,kind_other b0]
      rfl
    · intro l hl _
      rw [regs]
    · exact ram

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
