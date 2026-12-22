import Kernel.Proofs.RngSites
import Kernel.Proofs.ByteFrame

namespace Kernel.Proofs.Direct.Rng
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

abbrev Regs := Vector Addr 32

def offset (i : Nat) : Addr := BitVec.ofNat 64 (4*i)
def src (i : Nat) : Addr := BitVec.ofNat 64 (0x801000 + 4*i)
def dst (i : Nat) : Addr := BitVec.ofNat 64 (0x629940 + 4*i)
def dword (m : Ram) (i : Nat) := memLoad m (src i) 32

def copy (m : Ram) (i : Nat) := memStore m (dst i) (dword m i)

def updated (rs : Regs) (m : Ram) (i : Nat) : Regs :=
  Vector.set (Vector.set rs 1 ((dword m i).setWidth 64)) 0 (offset (i+1))

def nextPc (i : Nat) : Addr := if i = 8 then 0x2067c3 else 0x2067b0

def iteration (rs : Regs) (m : Ram) (fl : Addr) (i : Nat) : View :=
  ⟨nextPc (i+1),updated rs m i,(cmpSpec (offset (i+1)) 32).store fl,copy m i⟩

theorem incr (i : Nat) : (addSpec (offset i) 4#64).1 = offset (i+1) := by
  change BitVec.ofNat 64 (4*i) + BitVec.ofNat 64 4 = _
  rw [← BitVec.ofNat_add,offset,Nat.mul_succ]

theorem loop_branch (i : Nat) (hi : i ≤ 8) :
    (if condHolds 5#4 (cmpSpec (offset i) 32#64) then 0x2067b0#64 else 0x2067c3#64) =
      nextPc i := by
  have eq : offset i = 32 ↔ i = 8 := by
    rw [offset,addr_eq,addr_nat (by omega)]
    change 4*i = 32 ↔ _; omega
  change (if (!(offset i - 32 == 0)) then 0x2067b0#64 else 0x2067c3#64) = _
  by_cases he : i = 8
  · subst i; decide
  · have ne := mt eq.mp he
    have hn : offset i - 32#64 ≠ 0#64 := fun h => ne (by simpa using BitVec.sub_eq_iff_eq_add.mp h)
    simp [nextPc,he,hn]

theorem cycle (rs : Regs) (m : Ram) (fl : Addr) (p : rs[7] = 0x801000)
    (i : Nat) (hi : i < 8) (o : rs[0] = offset i) :
    Cert 5 ⟨0x2067b0,rs,fl,m⟩ (· = iteration rs m fl i) := by
  rng_cycle [p,o,offset]
  apply Cert.done
  have source : 0x801000 + offset i = src i := (BitVec.ofNat_add 0x801000 (4*i)).symm
  have dest : offset i + 0x629940#64 = dst i := by
    rw [BitVec.add_comm]; exact (BitVec.ofNat_add 0x629940 (4*i)).symm
  rw [o,p,incr,loop_branch _ (by omega),source,dest]
  rfl

end Kernel.Proofs.Direct.Rng
