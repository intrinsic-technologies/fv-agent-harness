import Kernel.Proofs.ProcRecoveryIdent
import Kernel.Proofs.WordCompareElf
import Kernel.Proofs.ProcRecoveryCount

namespace Kernel.Proofs.Direct.ProcRecovery.Header
open X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader Kernel.Spec.World
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def Fields (m : Ram) := Magic.Valid m ∧ WordCompare.Elf.Valid m

theorem all_iff (m : Ram) :
    EhdrMagicValid m ↔ Fields m ∧ Count.rejects (Count.value m) = false := by
  rw [Count.accepted_iff]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,i,l,u⟩
    exact ⟨⟨⟨a,b,c,d,e,f⟩,g,h,i⟩,l,u⟩
  · rintro ⟨⟨⟨a,b,c,d,e,f⟩,g,h,i⟩,l,u⟩
    exact ⟨a,b,c,d,e,f,g,h,i,l,u⟩

structure Post (x y : View) : Prop where
  pc : y.pc = 0x205ff6 ∨ y.pc = 0x206198
  success : y.pc = 0x205ff6 ↔ Fields x.ram
  regs : y.regs = x.regs
  ram : y.ram = x.ram

variable {x y : View}

def cost (m : Ram) := Magic.checks.cost m +
  if Magic.checks.valid m then WordCompare.Elf.steps m else 0

theorem run (ip : x.pc = 0x205f7e) : Cert (cost x.ram) x (Post x) := by
  unfold cost
  refine (Magic.run ip).bind fun y b => ?_
  by_cases ok : Magic.checks.valid x.ram = true
  · rw [ite_eq_left ok]
    have pc : y.pc = 0x205fcc := by simp [b.pc,ok]
    have word := WordCompare.Elf.run pc
    rw [b.ram] at word
    refine word.weaken fun z w => ⟨w.pc,?_,w.regs.trans b.regs,w.ram.trans b.ram⟩
    rw [w.success,b.ram,Fields]
    exact ⟨fun v => ⟨(Magic.valid_iff _).mp ok,v⟩,And.right⟩
  · rw [ite_eq_right ok]
    have bad : y.pc = 0x206198 := by rw [b.pc,ite_eq_right ok]
    refine .done ⟨.inr bad,?_,b.regs,b.ram⟩
    rw [bad]
    exact iff_of_false (by decide) (fun h => ok ((Magic.valid_iff _).mpr h.1))

theorem accepted (ip : x.pc = 0x205f7e) (h : EhdrMagicValid x.ram) :
    Cert 18 x (fun y => y.pc = 0x205ff6 ∧ y.regs = x.regs ∧ y.ram = x.ram) := by
  have fields := ((all_iff _).mp h).1
  refine (Magic.accepted ip h).bind (m := 6) fun y b => ?_
  have pc : y.pc = 0x205fcc := b.pc
  have valid : WordCompare.Elf.Valid y.ram := b.ram.symm ▸ fields.2
  refine (WordCompare.Elf.accepted pc valid).weaken ?_
  rintro z ⟨p,r,m⟩
  exact ⟨p,r.trans b.regs,m.trans b.ram⟩

end Kernel.Proofs.Direct.ProcRecovery.Header
