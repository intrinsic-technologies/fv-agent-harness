import Kernel.Proofs.UserImageRunLeaves
import Kernel.Proofs.UserImageRunSource

namespace Kernel.Proofs.Direct.UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable SlotMap
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def scanPc (s : Fin 16) (i : Nat) : Addr :=
  if i = hugePages s then 0x20bc02 else 0x20bbf0

structure Scan (s : Fin 16) (x : View) (i : Nat) (y : View) : Prop where
  pc : y.pc = scanPc s i
  index : y.regs[1] = bump i
  ptr : y.regs[6] = table s 35
  src : y.regs[14] = bump (hugePages s)
  regs : KeepsRegs [1] x.regs y.regs
  mem : y.ram = x.ram

structure Checked (s d : Fin 16) (x y : View) : Prop where
  regs : KeepsRegs [1] x.regs y.regs
  mem : y.ram = x.ram
  result : (y.pc = 0x20bc02 ∧ Fits x.ram s d) ∨
    (y.pc = 0x20bd81 ∧ ∃ i, hugePages d ≤ i ∧ i < hugePages s ∧ PresentLarge x.ram s i)

variable {s d : Fin 16} {x y z : View} {i : Nat}

theorem capacity_test (d s : Fin 16) :
    (if condHolds 3#4 (cmpSpec (bump (hugePages d)) (bump (hugePages s)))
      then 0x20bc02#64 else 0x20bbe9#64) =
      (if hugePages d < hugePages s then 0x20bbe9#64 else 0x20bc02#64) := by
  change (if !decide ((bump (hugePages d)).toNat < (bump (hugePages s)).toNat)
    then _ else _) = _
  have hd := hugePages_bound d
  have hs := hugePages_bound s
  unfold bump
  rw [addr_nat (by omega),addr_nat (by omega)]
  by_cases h : hugePages d < hugePages s <;> simp [h]

theorem scan_skip (pc : x.pc = 0x20bbe4) (idx : x.regs[1] = bump (hugePages d))
    (src : x.regs[14] = bump (hugePages s)) (ge : hugePages s ≤ hugePages d) :
    Cert 2 x (Checked s d x) := by
  apply Cert.atPc pc
  image_scan_test [idx,src]
  apply Cert.done
  refine ⟨KeepsRegs.refl _ _,rfl,.inl ⟨?_,fun _ lo hi => by omega⟩⟩
  exact (capacity_test d s).trans (ite_eq_right (by omega))

theorem scan_enter (pc : x.pc = 0x20bbe4) (idx : x.regs[1] = bump (hugePages d))
    (ptr : x.regs[6] = table s 35) (src : x.regs[14] = bump (hugePages s))
    (lt : hugePages d < hugePages s) : Cert 3 x (Scan s x (hugePages d)) := by
  apply Cert.atPc pc
  image_scan_test [idx,src]
  simp only [capacity_test,ite_eq_left lt]
  image_scan_pad []
  apply Cert.done
  exact ⟨by simp [scanPc,Nat.ne_of_lt lt],idx,ptr,src,KeepsRegs.refl _ _,rfl⟩

theorem scan_branch (hi : i < hugePages s) :
    (if condHolds 5 (cmpSpec (bump (hugePages s)) (bump (i+1)))
       then 0x20bbf0#64 else 0x20bc02#64) = scanPc s (i+1) := by
  have bound := hugePages_bound s
  have exchange (a b : Addr) : (a == b) = (b == a) := by bv_kernel
  rw [neq_branch,exchange,← neq_branch]
  exact bump_branch (limit := hugePages s) (i+1) hi (by omega) _ _

theorem Scan.tail (scan : Scan s x i y) (hi : i < hugePages s)
    (pc : z.pc = 0x20bbfa) (regs : z.regs = y.regs) (mem : z.ram = y.ram) :
    Cert 3 z (Scan s x (i+1)) := by
  apply Cert.atPc pc
  image_scan_tail [regs,scan.index,scan.src,bump_next]
  apply Cert.done
  refine ⟨scan_branch hi,?_,?_,?_,?_,mem.trans scan.mem⟩
  · simp
  · simp [scan.ptr]
  · simp [scan.src]
  · intro j hj keep
    have ne : 1 ≠ j := fun e => keep (by simp [e])
    simp [ne]
    exact scan.regs j hj keep

theorem Scan.finish (scan : Scan s x (hugePages s) y) (fit : Fits x.ram s d) : Checked s d x y :=
  ⟨scan.regs,scan.mem,.inl ⟨scan.pc.trans (by simp [scanPc]),fit⟩⟩

end Kernel.Proofs.Direct.UserImage
