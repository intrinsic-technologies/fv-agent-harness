import Kernel.Proofs.FsRunReadBegin
import Kernel.Proofs.FsRecoverySlotInodeForms

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Read
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem ip20343f : Site 0x20343f (Direct.PrepMap.test32 0xc9) :=
  ⟨PrepMap.test32_ok _ rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

def pos (x : View) (k : Nat) := x.regs[6].toNat+k
def part (x : View) (i k : Nat) := min (4096-pos x k%4096) (length x i-k)

structure Sized (x : View) (i k : Nat) (y z : View) : Prop where
  pc : z.pc = 0x20342f
  offset : z.regs[0] = bump (pos x k%4096)
  index : z.regs[1] = bump (pos x k/4096)
  count : z.regs[12] = bump (part x i k)
  rest : KeepsRegs [0,1,2,12] y.regs z.regs
  ram : z.ram = y.ram

variable {x y : View} {i k n : Nat} {s ret d : Addr}

theorem part_bounds (h : k < length x i) :
    0 < part x i k ∧ pos x k%4096 + part x i k ≤ 4096 ∧ k+part x i k ≤ length x i := by
  unfold part
  omega

theorem file_index (h : k < length x i) (hi : i < 256) (fs : RamfsInv poolWords x.ram) :
    pos x k / 4096 < 2048 := by
  have := length_fits (by omega : 0 < length x i) hi fs
  unfold pos
  omega

theorem current (a : Addr) (k : Nat) : bump k + a = bump (a.toNat+k) := by
  rw [BitVec.add_comm,← bump_add]
  simp [bump]

theorem mask (n : Nat) :
    ((bump n).setWidth 32 &&& 0xfff#32).setWidth 64 = bump (n%4096) := by
  have eq : (0xfff#32).toNat = 2^12-1 := rfl
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,BitVec.toNat_and,eq,Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_setWidth,bump,bump,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

theorem wide_mask (n : Nat) :
    ((bump n).setWidth 32).setWidth 64 &&& 0xfff#64 = bump (n%4096) := by
  simpa using mask n

theorem masked (af : Bool) (v : BitVec 32) : (andSpec af v 0xfff#32).1 = v &&& 0xfff#32 := rfl

theorem block_index (small : n/4096 < 2048) : bump n >>> 12 = bump (n/4096) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,bump,bump,addr_nat (by omega),
    addr_nat (by omega)]

theorem remaining {k n : Nat} (le : k ≤ n) : bump n - bump k = bump (n-k) := by
  apply BitVec.sub_eq_iff_eq_add.mpr
  rw [bump_add,Nat.sub_add_cancel le]

theorem select_part (x : View) (i k : Nat) (le : k < length x i) :
    let avail := 0x1000#64 - bump (pos x k%4096)
    let left := bump (length x i) - bump k
    (if condHolds 2#4 (cmpSpec avail left) then avail else left) = bump (part x i k) := by
  have bound := length_bound x i
  have room : 0x1000#64 - bump (pos x k%4096) = bump (4096-pos x k%4096) :=
    remaining (by omega : pos x k%4096 ≤ 4096)
  dsimp only
  rw [select_min,room,remaining (Nat.le_of_lt le)]
  unfold part bump
  rw [addr_nat (by omega),addr_nat (by omega)]

theorem chunk (h : Loop x i s ret d k y) (idx : pos x k/4096 < 2048) :
    Cert 10 y (Sized x i k y) := by
  have cur : y.regs[14]+y.regs[15] = bump (pos x k) := by
    rw [h.done,h.off,current]; rfl
  have left := h.count
  have choose := select_part x i k h.more
  dsimp only at choose
  apply Cert.atPc h.pc
  slot_step ip20340b with [cur]
  slot_step ip20340f with [cur]
  slot_step ip203411 with [Direct.PrepPci.andEax,masked,wide_mask]
  slot_step ip203416 with [wide_mask]
  slot_step ip20341b with [Direct.UserMap.sub64,wide_mask]
  slot_step ip20341e with [left]
  slot_step ip203421 with [Direct.UserMap.sub64,h.done]
  slot_step ip203424 with []
  slot_step ip203427 with [choose]
  slot_step ip20342b with [block_index idx]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,rfl⟩
  · first | (simp; done) | simp [wide_mask]
  · first | (simp; done) | simp [block_index idx]
  · first | (simp; done) | simp [choose]
  · intro j hj free
    simp at free
    simp (disch := omega)

end Kernel.Proofs.Direct.SlotModel.FsRun.Read
