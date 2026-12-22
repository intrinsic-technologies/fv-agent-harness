import Kernel.Proofs.UserAllocRunMunmapBodySites
import Kernel.Proofs.UserMapRunSmall

namespace Kernel.Proofs.Direct.UserAlloc.Unmap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000

def stack (x : View) := memStore (memStore (memStore (memStore (memStore
  x.ram 0x123ff10 x.regs[5]) 0x123ff08 x.regs[15]) 0x123ff00 x.regs[14])
  0x123fef8 x.regs[3]) 0x123fef0 x.regs[0]

theorem stack_frame (x : View) : Frame (fun p => ¬ Window 0x123fef0 40 p) x.ram (stack x) := by
  direct_frame [stack]

structure Entered (x : View) (pc : Addr) (y : View) : Prop where
  pc_eq : y.pc = pc
  sp : y.regs[4] = 0x123fef0
  bp : y.regs[5] = 0x123ff10
  regs : KeepsRegs [0,4,5] x.regs y.regs
  ram : y.ram = stack x

variable {x y : View} {a n : Addr}

theorem window_test (a : Addr) :
    a >>> 26 = 0x40#64 ↔ UserMap.Small a := by
  rw [addr_eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  unfold UserMap.Small
  change a.toNat / 2^26 = 64 ↔ _
  omega

theorem next_pc (a : Addr) :
    (if condHolds 5#4 (cmpSpec (a >>> 26) 0x40#64) then 0x20bace#64 else 0x20baa7#64) =
      if a >>> 26 = 0x40#64 then 0x20baa7 else 0x20bace := by
  rw [show condHolds 5#4 (cmpSpec (a >>> 26) 0x40#64) = !(a >>> 26 == 0x40#64) from
    neq_branch _ _]
  by_cases eq : a >>> 26 = 0x40#64 <;> simp [eq]

theorem enter (pc : x.pc = 0x20ba90) (sp : x.regs[4] = 0x123ff18) :
    Cert 10 x (Entered x (if x.regs[6] >>> 26 = 0x40#64 then 0x20baa7 else 0x20bace)) := by
  apply Cert.atPc pc
  alloc_unmap_enter [sp]
  apply Cert.done
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [next_pc]
  · simp
  · simp
  · intro j hj keep
    simp at keep
    simp (disch := omega)
  · rfl

theorem room_test (small : UserMap.Small a) (n : Addr) :
    (if condHolds 2#4 (cmpSpec (0x104000000#64-a) n) then 0x20bace#64 else 0x20bab9#64) =
      if a.toNat + n.toNat ≤ 0x104000000 then 0x20bab9 else 0x20bace := by
  change (if decide ((0x104000000#64-a).toNat < n.toNat) then _ else _) = _
  have hi : a ≤ 0x104000000#64 := BitVec.le_def.mpr (Nat.le_of_lt small.2)
  have within : a.toNat < 0x104000000 := small.2
  rw [BitVec.toNat_sub_of_le hi]
  simp only [BitVec.reduceToNat,decide_eq_true_eq]
  split <;> split <;> first | rfl | omega

theorem room (en : Entered x 0x20baa7 y) (small : UserMap.Small x.regs[6]) :
    Cert 4 y (Entered x (if x.regs[6].toNat + x.regs[2].toNat ≤ 0x104000000 then
      0x20bab9 else 0x20bace)) := by
  have va := en.regs 6 (by decide) (by decide)
  have len := en.regs 2 (by decide) (by decide)
  apply Cert.atPc en.pc_eq
  alloc_unmap_room [va,len,UserMap.sub64,UserMap.sub_value]
  apply Cert.done
  refine ⟨?_,?_,?_,?_,en.ram⟩
  · simpa using room_test small x.regs[2]
  · simp [en.sp]
  · simp [en.bp]
  · intro j hj keep
    have e := en.regs j hj keep
    simp at keep
    simp (disch := omega) [e]

def fits (a n : Addr) := UserMap.Small a ∧ a.toNat + n.toNat ≤ 0x104000000

instance (a n : Addr) : Decidable (fits a n) := by
  unfold fits UserMap.Small
  infer_instance

end Kernel.Proofs.Direct.UserAlloc.Unmap
