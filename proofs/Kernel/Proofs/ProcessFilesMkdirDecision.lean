import Kernel.Proofs.FamilyPathsMkdirReplay

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun (Regs)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {i : Fin 16} {rs : Regs} {m : Ram} {x : View}

def MkdirEarly (x : View) (v : Addr) : Prop :=
  (x.regs[0] ≠ 0 ∧ v = x.regs[0]) ∨
  (x.regs[0] = 0 ∧
    (memLoad x.ram 0x123fee0 32 ≠ 0xffffffff ∨ memLoad x.ram 0x629400 8 = 0) ∧
    v = 0xffffffffffffffef)

def MkdirMissing (x : View) : Prop :=
  x.regs[0] = 0 ∧ memLoad x.ram 0x123fee0 32 = 0xffffffff ∧ memLoad x.ram 0x629400 8 ≠ 0

theorem MkdirResolved.decideName (h : MkdirResolved i rs m x) :
    (∃ cost r, MkdirEarly x r ∧
      Registry.PC.PhysicalJournal.Cert cost x (PathReturn rs r x.ram)) ∨
    (MkdirMissing x ∧ (memLoad x.ram 0x123fedc 32).toNat < 256 ∧
      Registry.PC.PhysicalJournal.Cert 7 x (MkdirParent i rs x.ram)) := by
  have test := PathsReplay.Direct.SlotModel.FsRun.Paths.mkdirTest h.pc
  by_cases ok : x.regs[0] = 0
  case neg =>
    refine .inl ⟨2+8,x.regs[0],.inl ⟨ok,rfl⟩,test.bind ?_⟩
    rintro y ⟨pc,regs,mem⟩
    rw [ite_eq_right ok] at pc
    rw [← regs,← mem]
    exact PathsReplay.Direct.SlotModel.FsRun.Paths.mkdirReturn pc (by rw [regs,h.sp]) (by rw [mem]; exact h.saved) (by rw [mem]; exact h.ret)
  have check : Registry.PC.PhysicalJournal.Cert (2+3) x (fun y =>
      y.pc = (if memLoad x.ram 0x123fee0 32 = 0xffffffff then 0x204651 else 0x20462d) ∧
      y.regs[0] = 0xffffffffffffffef ∧ KeepsRegs [0] x.regs y.regs ∧ y.ram = x.ram) := by
    refine test.bind ?_
    rintro y ⟨pc,regs,mem⟩
    rw [ite_eq_left ok] at pc
    rw [← regs,← mem]
    exact PathsReplay.Direct.SlotModel.FsRun.Paths.mkdirExists pc (by rw [regs,h.bp])
  have ret : ∀ y : View, y.pc = 0x20462d → y.regs[0] = 0xffffffffffffffef →
      KeepsRegs [0] x.regs y.regs → y.ram = x.ram →
      Registry.PC.PhysicalJournal.Cert 8 y (PathReturn rs 0xffffffffffffffef x.ram) := by
    intro y pc value keep mem
    rw [← value,← mem]
    exact PathsReplay.Direct.SlotModel.FsRun.Paths.mkdirReturn pc ((keep 4 (by decide) (by decide)).trans h.sp)
      (by rw [mem]; exact h.saved) (by rw [mem]; exact h.ret)
  by_cases absent : memLoad x.ram 0x123fee0 32 = 0xffffffff
  case neg =>
    refine .inl ⟨5+8,0xffffffffffffffef,.inr ⟨ok,.inl absent,rfl⟩,check.bind ?_⟩
    rintro y ⟨pc,value,keep,mem⟩
    exact ret y (pc.trans (ite_eq_right absent)) value keep mem
  have full : Registry.PC.PhysicalJournal.Cert (5+2) x (fun y =>
      y.pc = (if memLoad x.ram 0x629400 8 = 0 then 0x20462d else 0x20465a) ∧
      y.regs[0] = 0xffffffffffffffef ∧ KeepsRegs [0] x.regs y.regs ∧ y.ram = x.ram) := by
    refine check.bind ?_
    rintro y ⟨pc,value,keep,mem⟩
    refine (PathsReplay.Direct.SlotModel.FsRun.Paths.mkdirEmpty (pc.trans (ite_eq_left absent))).weaken ?_
    rintro z ⟨ip,regs,ram⟩
    rw [regs,ram,mem]
    rw [mem] at ip
    exact ⟨ip,value,keep,rfl⟩
  by_cases empty : memLoad x.ram 0x629400 8 = 0
  · refine .inl ⟨7+8,0xffffffffffffffef,.inr ⟨ok,.inr empty,rfl⟩,full.bind ?_⟩
    rintro y ⟨pc,value,keep,mem⟩
    exact ret y (pc.trans (ite_eq_left empty)) value keep mem
  · refine .inr ⟨⟨ok,absent,empty⟩,h.success ok,full.weaken ?_⟩
    rintro y ⟨pc,_,keep,mem⟩
    exact ⟨pc.trans (ite_eq_right empty),(keep 4 (by decide) (by decide)).trans h.sp,
      (keep 5 (by decide) (by decide)).trans h.bp,(keep 3 (by decide) (by decide)).trans h.bx,
      (keep 14 (by decide) (by decide)).trans h.mode,mem⟩

theorem MkdirEarly.code {v : Addr} (a : MkdirEarly x v)
    (bad : x.regs[0] ≠ 0 → x.regs[0].msb = true)
    (ne : x.regs[0] ≠ 0xffffffffffffffef) :
    v.msb = true ∧ (v = 0xffffffffffffffef → x.regs[0] = 0 ∧
      (memLoad x.ram 0x123fee0 32 ≠ 0xffffffff ∨ memLoad x.ram 0x629400 8 = 0)) := by
  rcases a with ⟨nz,rfl⟩ | ⟨ok,found,rfl⟩
  · exact ⟨bad nz,fun eq => (ne eq).elim⟩
  exact ⟨by decide,fun _ => ⟨ok,found⟩⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths
