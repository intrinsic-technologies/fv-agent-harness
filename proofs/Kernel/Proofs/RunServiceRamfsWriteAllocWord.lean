import Kernel.Proofs.RunServiceRamfsWriteAllocScan
import Kernel.Proofs.FsRunRecords
import Kernel.Proofs.FsRunPool

namespace Kernel.Proofs.Direct.SlotModel.RamfsWrite
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open _root_.Kernel.Proofs.Direct.FsRun _root_.Kernel.Proofs.KernelObjects.Ramfs
open _root_.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

abbrev hintOf (y : View) (s : Addr) : Addr := memLoad (scratch y s) 0x4292e8#64 64

def wordIdx (h u : Nat) : Nat := if poolWords ≤ h + u then h + u - poolWords else h + u

structure ScanAt (y : View) (s : Addr) (u : Nat) (z : View) : Prop where
  pc : z.pc = 0x203640
  bx : z.regs[3] = bump (64*u)
  r12 : z.regs[12] = bump u
  sp : z.regs[4] = s+16
  bp : z.regs[5] = s+128
  keep : KeepsRegs [0,1,2,3,6,7,8,9,10,11,12,14] y.regs z.regs
  ram : z.ram = scratch y s

structure WordAt (y : View) (s : Addr) (u : Nat) (z : View) : Prop where
  pc : z.pc = 0x203662
  bx : z.regs[3] = bump (64*u)
  r12 : z.regs[12] = bump u
  sp : z.regs[4] = s+16
  bp : z.regs[5] = s+128
  si : z.regs[6] = bump (wordIdx (hintOf y s).toNat u)
  word : z.regs[8] = bitmapWord (scratch y s) (wordIdx (hintOf y s).toNat u)
  hint : z.regs[14] = hintOf y s
  keep : KeepsRegs [0,1,2,3,6,7,8,9,10,11,12,14] y.regs z.regs
  ram : z.ram = scratch y s

variable {x y z : View} {s : Addr} {u : Nat}

theorem pool_words : poolWords = 176128 := by decide

theorem records_inside {a : Addr} {n : Nat} (lo : 0x20d000 ≤ a.toNat)
    (hi : a.toNat + n ≤ 0x629300) : Inside Inputs a n :=
  ⟨by omega,by omega,fun _ l h => Records.input (by unfold Records; omega)⟩

theorem wordIdx_lt {h : Nat} (hh : h < poolWords) (hu : u < poolWords) :
    wordIdx h u < poolWords := by
  unfold wordIdx
  split <;> omega

theorem word_input {j : Nat} (hj : j < poolWords) : Inside Inputs (bitmapAddr j) 8 := by
  rw [pool_words] at hj
  have := bitmapAddr_bounds (w := j) (by omega)
  exact records_inside (by omega) (by omega)

theorem word_ea (j : Nat) : (bump j <<< 3) + 0x429300#64 = bitmapAddr j := by
  rw [scaled,BitVec.add_comm]
  unfold bitmapAddr
  first
  | rw [BitVec.ofNat_add]
  | (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add,BitVec.toNat_ofNat]; omega)

theorem idx_value {a : Addr} (ha : a.toNat < poolWords) (hu : u < poolWords) :
    (a + bump u) - (if condHolds 3#4 (cmpSpec (a + bump u) (bump poolWords))
      then bump poolWords else 0#64) = bump (wordIdx a.toNat u) := by
  rw [pool_words] at ha hu
  have e1 : a + bump u = bump (a.toNat + u) := by
    apply BitVec.eq_of_toNat_eq
    simp only [bump,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  have e2 : (bump (a.toNat + u)).toNat = a.toNat + u := addr_nat (by omega)
  have e3 : (bump poolWords).toNat = poolWords := addr_nat (by rw [pool_words]; decide)
  rw [show (3#4 : BitVec 4) = 3 from rfl,e1,PrepParams.cmp_jae,e2,e3]
  unfold wordIdx
  rw [pool_words]
  by_cases c : 176128 ≤ a.toNat + u
  · rw [ite_eq_left (decide_eq_true c),ite_eq_left c]
    apply BitVec.eq_of_toNat_eq
    simp only [bump,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  · rw [ite_eq_right (by simp [c]),ite_eq_right c]
    apply BitVec.eq_of_toNat_eq
    simp only [bump,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega

theorem hint_ea (v : View) (pc : v.pc = 0x203640) :
    v.ea (.rip 0x225ca1) (3 + (AddrMode.rip 0x225ca1).tail.length) = 0x4292e8#64 := by
  change v.pc + BitVec.ofNat 64 (3 + (AddrMode.rip 0x225ca1).tail.length) +
    (0x225ca1#32).signExtend 64 = 0x4292e8#64
  rw [pc]
  decide +kernel

theorem hint_guard (v : View) (pc : v.pc = 0x203640) :
    (Direct.Form.load64 0x4c 6 (.rip 0x225ca1)).guard v := by
  change Inside Inputs (v.ea (.rip 0x225ca1) (3 + (AddrMode.rip 0x225ca1).tail.length)) 8
  rw [hint_ea v pc]
  exact records_inside (by decide) (by decide)

theorem hint_len : (AddrMode.rip 0x225ca1).tail.length = 4 := by decide

theorem hint_next : (0x203640 : Addr) + BitVec.ofNat 64 (3+4) = 0x203647 := by decide

theorem hintLoad {v : View} (ip : v.pc = 0x203640) :
    Cert 1 v (fun w => w.pc = 0x203647 ∧ w.regs[14] = memLoad v.ram 0x4292e8#64 64 ∧
      (∀ j (hj : j < 32), j ≠ 14 → w.regs[j] = v.regs[j]) ∧ w.ram = v.ram) := by
  refine Cert.issue ip203640 ip (hint_guard v ip) fun _ => ?_
  change Cert 0 ⟨v.pc + BitVec.ofNat 64 (3 + (AddrMode.rip 0x225ca1).tail.length),
    Vector.set v.regs 14 (memLoad v.ram
      (v.ea (.rip 0x225ca1) (3 + (AddrMode.rip 0x225ca1).tail.length)) 64),v.flags,v.ram⟩ _
  rw [hint_ea v ip,ip,hint_len]
  refine .done ⟨hint_next,by simp,fun j hj ne => ?_,rfl⟩
  simp [Ne.symm ne]

theorem leaSum {v : View} (ip : v.pc = 0x203647) :
    Cert 1 v (fun w => w.pc = 0x20364b ∧ w.regs[6] = v.regs[14] + v.regs[12] ∧
      (∀ j (hj : j < 32), j ≠ 6 → w.regs[j] = v.regs[j]) ∧ w.ram = v.ram) := by
  apply Cert.atPc ip
  slot_step ip203647 with [Direct.Form.lea]
  refine .done ⟨by simp,?_,fun j hj ne => ?_,by simp⟩
  · first
    | (simp; done)
    | (simp; rfl)
    | (simp [BitVec.add_comm]; done)
  · simp [Ne.symm ne]

end Kernel.Proofs.Direct.SlotModel.RamfsWrite
