import Kernel.Proofs.PrepNmiIdtAssemble

namespace Kernel.Proofs.Direct.PrepNmi.Idt
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

variable {x : View} {v : Fin 32}

theorem position (ip : x.pc = 0x2002b6) (i : x.reg 1 = index v)
    (a : x.reg 0 = Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries v) (d : x.reg 2 = (staged v).1) :
    Chain x (fun y => y.pc = 0x2002bd ∧ y.reg 1 = index v ∧
      y.reg 0 = Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries v ∧ y.reg 2 = (staged v).1 ∧
      y.reg 6 = offset v ∧ y.ram = x.ram) := by
  have scale : ∀ j : Fin 32, index j <<< 4 = offset j := by decide
  refine copy_index.issue ip (fun _ => ?_)
  refine scale_index.issue rfl (fun _ => ?_)
  refine .done ⟨rfl,?_,?_,?_,?_,rfl⟩
  · simpa [wrote_reg] using i
  · simpa [wrote_reg] using a
  · simpa [wrote_reg] using d
  · simp only [wrote_reg,↓reduceIte,i,scale]

theorem high_word (ip : x.pc = 0x2002c4) (i : x.reg 1 = index v)
    (a : x.reg 0 = Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries v) (s : x.reg 6 = offset v) :
    Chain x (fun y => y.pc = 0x2002cf ∧ y.reg 1 = index v ∧
      y.ram = memStore x.ram (dest v + 8) (staged v).2) := by
  refine get_high.issue ip ?_
  intro flags
  let z := wrote x 0x2002c8 0 (x.reg 0 >>> 32) flags
  have k : z.reg 6 = offset v := by simpa [z,wrote_reg] using s
  have eq : z.reg 0 = (staged v).2 := by
    unfold z
    rw [wrote_reg,ite_eq_left rfl,a,high_staged]
  change Chain z _
  refine write_word v true rfl k (.done ⟨rfl,?_,?_⟩)
  · change z.reg 1 = _
    simpa [z,wrote_reg] using i
  · change memStore x.ram (dest v + 8) (z.reg 0) = _
    rw [eq]

theorem store_pair (ip : x.pc = 0x2002bd) (i : x.reg 1 = index v)
    (a : x.reg 0 = Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries v) (d : x.reg 2 = (staged v).1) (s : x.reg 6 = offset v) :
    Chain x (fun y => y.pc = 0x2002cf ∧ y.reg 1 = index v ∧ y.ram = put v x.ram) := by
  refine write_word v false ip s ?_
  change Chain ⟨0x2002c4,x.regs,x.flags,memStore x.ram (dest v) (x.reg 2)⟩ _
  rw [d]
  exact high_word (x := ⟨0x2002c4,x.regs,x.flags,memStore x.ram (dest v) (staged v).1⟩)
    rfl i a s

def nextIndex (v : Fin 32) : Addr := BitVec.ofNat 64 (v.val + 1)
def nextPc (v : Fin 32) : Addr := if v.val + 1 = 32 then 0x2002d7 else 0x20026d

theorem advance (ip : x.pc = 0x2002cf) (i : x.reg 1 = index v) :
    Chain x (fun y => y.pc = nextPc v ∧ y.reg 1 = nextIndex v ∧ y.ram = x.ram) := by
  have inc : ∀ j : Fin 32, ((index j).setWidth 32 + 1).setWidth 64 = nextIndex j := by decide
  have test : ∀ j : Fin 32,
      (if (nextIndex j).setWidth 32 = (32 : BitVec 8).signExtend 32 then
        (0x2002d7 : Addr) else 0x20026d) = nextPc j := by decide
  refine inc_index.issue ip ?_
  intro f
  let z := wrote x 0x2002d2 1 (((x.reg 1).setWidth 32 + 1).setWidth 64) f
  have eq : z.reg 1 = nextIndex v := by
    unfold z
    rw [wrote_reg,ite_eq_left rfl,i,inc]
  change Chain z _
  refine branch (fall := 0x2002d7) (taken := 0x20026d) cmp_end jump_back rfl rfl rfl
    (by unfold inText; decide) (by unfold inText; decide) (by unfold inText; decide) rfl ?_
  intro flags
  rw [eq,test]
  exact .done ⟨rfl,eq,rfl⟩

theorem iteration (ip : x.pc = 0x20026d) (i : x.reg 1 = index v) :
    Chain x (fun y => y.pc = nextPc v ∧ y.reg 1 = nextIndex v ∧ y.ram = put v x.ram) := by
  apply (assemble ip i).bind
  rintro y ⟨p,j,a,d,r⟩
  apply (position p j a d).bind
  rintro z ⟨q,k,b,e,s,t⟩
  apply (store_pair q k b e s).bind
  rintro u ⟨pu,l,g⟩
  apply (advance pu l).map
  rintro out ⟨po,m,h⟩
  exact ⟨po,m,by rw [h,g,t,r]⟩

end Kernel.Proofs.Direct.PrepNmi.Idt
