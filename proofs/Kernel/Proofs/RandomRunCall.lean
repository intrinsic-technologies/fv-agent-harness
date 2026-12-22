import Kernel.Proofs.RandomRunCallSites
import Kernel.Proofs.RandomRunClearSites
import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.RandomRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

def capped (n : Addr) := min n.toNat 4096
abbrev fault : Addr := 0xfffffffffffffff2
abbrev park : Addr := 0x4000000000000000

theorem clamp (n : Addr) :
    (if condHolds 2#4 (cmpSpec n 4096#64) then n else 4096#64) = bump (capped n) := by
  change (if decide (n.toNat < 4096) then n else 4096#64) = _
  by_cases lo : n.toNat < 4096
  · simp [capped,bump,lo,Nat.min_eq_left (Nat.le_of_lt lo)]
  · simp [capped,bump,lo,Nat.min_eq_right (Nat.le_of_not_lt lo)]

theorem capped_bound (n : Addr) : capped n ≤ 4096 := Nat.min_le_right _ _

theorem noPark {n res : Addr} (h : res = fault ∨ res = bump (capped n)) : res ≠ park := by
  rcases h with rfl|rfl
  · decide
  · intro e
    have a := capped_bound n
    have val := congrArg BitVec.toNat e
    rw [bump,addr_nat (by omega)] at val
    change capped n = 0x4000000000000000 at val
    omega

structure AccessCall (x y : View) : Prop where
  pc : y.pc = 0x205890
  sp : y.regs[4] = 0x123fe98
  bp : y.regs[5] = x.regs[5]
  proc : y.regs[7] = x.regs[7]
  user : y.regs[6] = x.regs[6]
  len : y.regs[2] = bump (capped x.regs[2])
  write : y.regs[1] = 1
  savedProc : y.regs[15] = x.regs[7]
  savedUser : y.regs[14] = x.regs[6]
  savedLen : y.regs[12] = x.regs[2]
  size : y.regs[3] = bump (capped x.regs[2])
  ram : y.ram = memStore x.ram 0x123fe98 0x206bf7#64

variable {x y : View}

theorem accessCall (pc : x.pc = 0x206bcd) (sp : x.regs[4] = 0x123fee8) :
    Cert 10 x (AccessCall x) := by
  apply Cert.atPc pc
  random_clamp [sp]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp
  · simp
  · simp
  · simp
  · simp
    exact clamp _
  · simp
  · simp
  · simp
  · simp
  · simp
    exact clamp _
  · rfl

theorem testNE (af : Bool) (v : Addr) : condHolds 5#4 (testSpec af v v) = !(v == 0) := by
  change (!(v &&& v == 0)) = _
  rw [BitVec.and_self]

structure AfterAccess (x y : View) : Prop where
  pc : y.pc = if x.regs[0] = 0 then 0x206c0a else 0x206cff
  result : y.regs[0] = fault
  regs : KeepsRegs [0,1] x.regs y.regs
  ram : y.ram = x.ram

theorem afterAccess (pc : x.pc = 0x206bf7) : Cert 4 x (AfterAccess x) := by
  apply Cert.atPc pc
  random_access [testNE]
  apply Cert.done
  refine ⟨?_,?_,?_,rfl⟩
  · by_cases e : x.regs[0] = 0 <;> simp [testNE,e]
  · simp [fault]
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]

theorem testEQ (af : Bool) (v : Addr) : condHolds 4#4 (testSpec af v v) = (v == 0) :=
  Form.test_equal _ _

structure GenerationStart (x y : View) : Prop where
  pc : y.pc = if x.regs[12] = 0 then 0x206c7b else 0x206c13
  regs : y.regs = x.regs
  ram : y.ram = memStore x.ram 0x123fee0 x.regs[14]

theorem checkLength (pc : x.pc = 0x206c0a) (bp : x.regs[5] = 0x123ff10) :
    Cert 3 x (GenerationStart x) := by
  apply Cert.atPc pc
  random_check_length [bp]
  apply Cert.done
  refine ⟨?_,rfl,rfl⟩
  simp [testEQ]

structure CopyCall (x y : View) : Prop where
  pc : y.pc = 0x205b90
  proc : y.regs[7] = x.regs[15]
  dst : y.regs[6] = x.regs[6]
  src : y.regs[2] = 0x629980
  len : y.regs[1] = x.regs[3]
  sp : y.regs[4] = 0x123fe98
  size : y.regs[3] = x.regs[3]
  ram : y.ram = memStore x.ram 0x123fe98 0x206cf1#64

theorem copyCall (pc : x.pc = 0x206ce1) (sp : x.regs[4] = 0x123fea0) :
    Cert 4 x (CopyCall x) := by
  apply Cert.atPc pc
  random_user_copy [sp]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp [sp]

structure Result (x y : View) : Prop where
  pc : y.pc = 0x206cff
  value : y.regs[0] = if x.regs[0] = 0 then x.regs[3] else fault
  sp : y.regs[4] = x.regs[4]
  ram : y.ram = x.ram

theorem copyResult (pc : x.pc = 0x206cf1) : Cert 3 x (Result x) := by
  apply Cert.atPc pc
  random_user_result [testEQ]
  apply Cert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · simp [fault]
  · simp

theorem leave (pc : x.pc = 0x206cff) (sp : x.regs[4] = 0x123fea0) :
    Cert 1 x (fun y => y.pc = 0x206d03 ∧ y.regs[4] = 0x123fee8 ∧
      y.regs[0] = x.regs[0] ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  random_leave []
  apply Cert.done
  simp [sp,Form.add_value]

end Kernel.Proofs.Direct.RandomRun
