import Kernel.Proofs.PrepCertEntryMemory
import Kernel.Proofs.PrepMemoryArray
import Kernel.Proofs.PrepMemoryCompare
import Kernel.Proofs.PrepParamsBranches
import Kernel.Proofs.PrepRamGuards

namespace Kernel.Proofs.Direct.PrepCert.Pairs
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.GrubBoot PrepMemory PrepMap
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def total (l : Loader) := 4 + l.sources.length

structure Data (w : InitialWorld) (l : Loader) (e : PlatformEnv) (m : Ram) : Prop where
  valid : l.Valid w e m
  bank : Entry.Bank m
  scan : Scanned w l l.sources.length m

structure Outer (l : Loader) (m : Ram) (i : Nat) (pc : Addr) (x : View) : Prop where
  ip : x.pc = pc
  sp : x.regs[4] = 0x123fef0
  bp : x.regs[5] = 0x123fff0
  ax : x.regs[0] = bump (total l)
  cx : x.regs[1] = bump (total l)
  dx : x.regs[2] = bump i
  ram : x.ram = m

structure Inner (w : InitialWorld) (l : Loader) (m : Ram) (i j : Nat) (pc : Addr) (x : View) :
    Prop extends Outer l m i pc x where
  di : x.regs[7].setWidth 32 = spanLo (stackSpan l w i)
  r8 : x.regs[8].setWidth 32 = spanHi (stackSpan l w i)
  r9 : x.regs[9] = bump j

structure Post (m : Ram) (x : View) : Prop where
  pc : x.pc = 0x20ab4c
  sp : x.regs[4] = 0x123fef0
  bp : x.regs[5] = 0x123fff0
  ram : x.ram = m

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {m : Ram} {i j : Nat}

theorem Data.size (d : Data w l e m) : total l ≤ 8 := by
  have count := PrepMap.count d.valid
  unfold total
  omega

theorem Data.lo (d : Data w l e m) (hi : i < total l) :
    Read m (spanAddr i) 4 := by
  have bound := span_nat (i := i) (Nat.lt_of_lt_of_le hi d.size)
  have := d.size
  exact PrepRam.stack_read d.bank (by omega) (by omega)

theorem Data.hi (d : Data w l e m) (hi : i < total l) :
    Read m (spanAddr i + 4) 4 := by
  have bound := span_nat (i := i) (Nat.lt_of_lt_of_le hi d.size)
  have := d.size
  have atEnd : (spanAddr i + 4).toNat = 0x123ff34 + 8*i := by
    simp only [BitVec.toNat_add,bound,BitVec.reduceToNat]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  exact PrepRam.stack_read d.bank (by omega) (by omega)

theorem ea (i : Nat) :
    0x123fff0#64 + (bump i <<< 3) + 0xffffffffffffff40#64 = spanAddr i :=
  span_ea i

theorem endEA (i : Nat) :
    0x123fff0#64 + (bump i <<< 3) + 0xffffffffffffff44#64 = spanAddr i + 4 := by
  rw [← ea,BitVec.add_assoc _ (0xffffffffffffff40#64) (4 : Addr)]
  rfl

theorem beq (hi : i ≤ 8) (hj : j ≤ 8) : (bump i == bump j) = decide (i = j) := by
  by_cases h : i = j
  · simp [h]
  have ne : bump i ≠ bump j := by
    intro eq
    have t := congrArg BitVec.toNat eq
    rw [bump,bump,addr_nat (by omega),addr_nat (by omega)] at t
    exact h t
  simp [ne,h]

theorem limit (l : Loader) :
    bump l.sources.length + 4#64 = bump (total l) := by
  rw [total,Nat.add_comm]
  exact bump_add _ _

theorem Data.limit32 (d : Data w l e m) :
    ((bump (total l)).setWidth 32).setWidth 64 = bump (total l) := by
  apply BitVec.setWidth_setWidth_eq_self
  have small := d.size
  change (BitVec.ofNat 64 (total l)).toNat < 2^32
  rw [addr_nat (by omega)]
  omega

end Kernel.Proofs.Direct.PrepCert.Pairs
