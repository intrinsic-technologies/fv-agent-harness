import Kernel.Proofs.PrepNmiIdtRegs
import Kernel.Proofs.PrepNmiIdtBranch

namespace Kernel.Proofs.Direct.PrepNmi.Idt
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1250000

variable {x : View} {v : Fin 32}

def segmented (a : Addr) : Addr :=
  let d := (a.setWidth 32).setWidth 64
  let d := (d.setWidth 32 &&& 0xffff).setWidth 64
  (d.setWidth 32 ||| 0x80000).setWidth 64

def baseWord (a : Addr) : Addr :=
  let s := ((a >>> 16).setWidth 32 &&& 0xffff).setWidth 64
  segmented a ||| (s <<< 48) ||| 0x8e0000000000

theorem base_staged : ∀ i : Fin 32,
    (if (index i).setWidth 32 = 1 then baseWord (Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries i) ||| 0x100000000
      else baseWord (Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries i)) = (staged i).1 := by decide +kernel

theorem high_staged : ∀ i : Fin 32, Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries i >>> 32 = (staged i).2 := by decide +kernel

theorem load_segment (ip : x.pc = 0x20026d) (i : x.reg 1 = index v) :
    Chain x (fun y => y.pc = 0x200283 ∧ y.reg 1 = index v ∧
      y.reg 0 = Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries v ∧ y.reg 2 = segmented (Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries v) ∧ y.ram = x.ram) := by
  refine read_pointer v ip i ?_
  refine move_low.issue rfl (fun _ => ?_)
  refine mask_low.issue rfl (fun _ => ?_)
  refine add_segment.issue rfl (fun _ => ?_)
  refine .done ⟨rfl,?_,?_,?_,rfl⟩
  · simpa [wrote_reg] using i
  · simp [wrote_reg]
  · simp [wrote_reg,segmented]

theorem set_attributes (ip : x.pc = 0x200283) (i : x.reg 1 = index v)
    (a : x.reg 0 = Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries v) (d : x.reg 2 = segmented (Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries v)) :
    Chain x (fun y => y.pc = 0x2002a4 ∧ y.reg 1 = index v ∧
      y.reg 0 = Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries v ∧ y.reg 2 = baseWord (Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries v) ∧ y.ram = x.ram) := by
  refine copy_pointer.issue ip (fun _ => ?_)
  refine get_middle.issue rfl (fun _ => ?_)
  refine mask_middle.issue rfl (fun _ => ?_)
  refine place_middle.issue rfl (fun _ => ?_)
  refine add_middle.issue rfl (fun _ => ?_)
  refine move_attributes.issue rfl (fun _ => ?_)
  refine add_attributes.issue rfl (fun _ => ?_)
  refine .done ⟨rfl,?_,?_,?_,rfl⟩
  · simpa [wrote_reg] using i
  · simpa [wrote_reg] using a
  · change x.reg 0#5 = _ at a
    change x.reg 2#5 = _ at d
    simp [wrote_reg,a,d,baseWord]

theorem debug (ip : x.pc = 0x2002a4) (i : x.reg 1 = index v)
    (a : x.reg 0 = Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries v) (d : x.reg 2 = baseWord (Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries v)) :
    Chain x (fun y => y.pc = 0x2002b6 ∧ y.reg 1 = index v ∧
      y.reg 0 = Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries v ∧ y.reg 2 = (staged v).1 ∧ y.ram = x.ram) := by
  refine branch (fall := 0x2002a9) (taken := 0x2002b6) cmp_debug skip_debug rfl rfl rfl
    (by unfold inText; decide) (by unfold inText; decide) (by unfold inText; decide) ip ?_
  intro flags
  rw [i,show (1 : BitVec 8).signExtend 32 = 1 by rfl]
  have h := base_staged v
  split
  · rename_i eq
    rw [ite_eq_left eq] at h
    refine move_ist.issue rfl (fun _ => ?_)
    refine add_ist.issue rfl (fun _ => ?_)
    refine .done ⟨rfl,?_,?_,?_,rfl⟩
    · simp only [wrote_reg,show (2 : BitVec 5) ≠ 1 by decide,show (6 : BitVec 5) ≠ 1 by decide,↓reduceIte]
      exact i
    · simp only [wrote_reg,show (2 : BitVec 5) ≠ 0 by decide,show (6 : BitVec 5) ≠ 0 by decide,↓reduceIte]
      exact a
    · simp only [wrote_reg,show (6 : BitVec 5) ≠ 2 by decide,↓reduceIte]
      change x.reg 2 ||| 0x100000000 = _
      rwa [d]
  · rename_i ne
    rw [ite_eq_right ne] at h
    exact .done ⟨rfl,i,a,d.trans h,rfl⟩

theorem assemble (ip : x.pc = 0x20026d) (i : x.reg 1 = index v) :
    Chain x (fun y => y.pc = 0x2002b6 ∧ y.reg 1 = index v ∧
      y.reg 0 = Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries v ∧ y.reg 2 = (staged v).1 ∧ y.ram = x.ram) := by
  apply (load_segment ip i).bind
  rintro y ⟨p,j,b,u,r⟩
  apply (set_attributes p j b u).bind
  rintro z ⟨q,k,c,g,t⟩
  apply (debug q k c g).map
  rintro _ ⟨h,l,a,d,m⟩
  exact ⟨h,l,a,d,m.trans (t.trans r)⟩

end Kernel.Proofs.Direct.PrepNmi.Idt
