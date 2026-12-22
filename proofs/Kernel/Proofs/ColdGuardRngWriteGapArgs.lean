import Kernel.Proofs.ColdGuardRngWriteGap
import Kernel.Proofs.FsRunRecords
import X86Proofs.Refine.Lemma.Masks

namespace Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.World
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def edge (n : Nat) := 4096*(n/4096)+4096

def gapEnd (x : View) (i : Nat) := min x.regs[6].toNat (edge (fileEnd x i))

def fillSize (x : View) (i : Nat) := gapEnd x i - fileEnd x i

def fillDest (x : View) (i : Nat) := kva (blockPa (finalBlock x i)) + bump (fileEnd x i%4096)

def fillPa (x : View) (i : Nat) := blockPa (finalBlock x i) + bump (fileEnd x i%4096)

structure Bounded (x : View) (s : Addr) (i : Nat) (y : View) : Prop
    extends GapRegs x s y where
  pc : y.pc = 0x20350a
  ax : y.regs[0] = bump (fileEnd x i)
  cx : y.regs[1] = bump (fileEnd x i%4096)
  si : y.regs[6] = (finalBlock x i).setWidth 64
  dx : y.regs[2] = bump (gapEnd x i)
  ram : y.ram = initial s x i

structure FillArgs (x : View) (s : Addr) (i : Nat) (y : View) : Prop
    extends GapRegs x s y where
  pc : y.pc = 0x20353a
  dst : y.regs[7] = fillDest x i
  src : y.regs[6] = 0
  len : y.regs[2] = bump (fillSize x i)
  ram : y.ram = initial s x i

variable {x y : View} {s : Addr} {i : Nat} {w : InitialWorld}

theorem fillBounds (gap : fileEnd x i < x.regs[6].toNat) :
    fileEnd x i < gapEnd x i ∧ fileEnd x i%4096 + fillSize x i ≤ 4096 := by
  unfold fillSize gapEnd edge
  omega

theorem fillSpan (fs : RamfsInv poolWords x.ram) (key : Direct.FsRun.Protected w x.ram)
    (hi : i < 256) (ordinary : i ≠ 2) (gap : fileEnd x i < x.regs[6].toNat)
    (idx : fileEnd x i/4096 < 2048) (nz : finalBlock x i ≠ 0) :
    PoolSpan w (fillDest x i) (fillPa x i) (fillSize x i) :=
  data_span fs key hi ordinary idx (fillBounds gap).2 nz

theorem nextEdge {n : Nat} (idx : n/4096 < 2048) :
    (bump n &&& 0xfffffffffffff000#64) + 4096#64 = bump (edge n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add,BitVec.toNat_and]
  change (((bump n).toNat &&& (2^64-2^12)) + 4096) % 2^64 = _
  rw [Refine.Masks.and_two_pow_sub_two_pow _ 64 12 (by decide),bump,addr_nat (by omega),
    bump,edge,addr_nat (by omega)]
  omega

theorem gapChoice (idx : fileEnd x i/4096 < 2048) :
    (if condHolds 3#4 (cmpSpec (bump (edge (fileEnd x i))) x.regs[6]) then x.regs[6]
      else bump (edge (fileEnd x i))) = bump (gapEnd x i) := by
  have small : (bump (edge (fileEnd x i))).toNat = edge (fileEnd x i) := by
    unfold bump edge
    rw [addr_nat (by omega)]
  rw [show 3#4 = (3 : BitVec 4) from rfl,PrepParams.cmp_jae,small,gapEnd]
  simp only [decide_eq_true_eq]
  split
  · rename_i le
    simp [Nat.min_eq_left le,bump]
  · rename_i gt
    rw [Nat.min_eq_right (Nat.le_of_not_ge gt)]

theorem boundGap (h : Located x s i y) (nz : finalBlock x i ≠ 0)
    (idx : fileEnd x i/4096 < 2048) : Cert 5 y (Bounded x s i) := by
  apply Cert.atPc (h.pc.trans (ite_eq_right nz))
  slot_step ip2034f2 with [h.ax]
  slot_step ip2034f5 with [Direct.UserAlloc.and64Imm32,Direct.UserAlloc.and_value]
  slot_step ip2034fc with [nextEdge idx]
  slot_step ip203503 with [h.bx]
  slot_step ip203506 with [h.bx,gapChoice idx]
  refine .done ⟨⟨?_,?_,?_,?_,?_⟩,rfl,?_,?_,?_,?_,h.ram⟩
  · simpa using h.sp
  · simpa using h.bp
  · simpa using h.bx
  · simpa using h.r14
  · intro j hj high
    simpa (disch := omega) using h.upper j hj high
  · simpa using h.ax
  · simpa using h.cx
  · simpa using h.si
  · first | (simp; done) | simp [gapChoice idx]

theorem fillArgs (h : Bounded x s i y) (st : Stack s)
    (base : poolBase x.ram = 0x100000000) (gap : fileEnd x i < x.regs[6].toNat) :
    Cert 12 y (FillArgs x s i) := by
  have rd : memLoad y.ram 0x20d000#64 64 = 0x100000000#64 := by
    have lo := st.lo
    rw [h.ram]
    refine Eq.trans ((initial_frame x i st).load ?_) base
    refine ⟨by decide,by decide,fun p a b => ?_⟩
    change 0x20d000 ≤ p.toNat at a
    change p.toNat < 0x20d000+8 at b
    unfold Window
    omega
  have shift (f : StatusFlags) (of af : Bool) (v : Addr) :
      (shlSpec f of af 12 v).1 = v <<< 12 := rfl
  have test (af : Bool) (v : Addr) : condHolds 4#4 (testSpec af v v) = (v == 0) :=
    Direct.Form.test_equal _ _
  have cut : y.regs[6].setWidth 32 = finalBlock x i := by rw [h.si]; simp
  have count : y.regs[2] - y.regs[0] = bump (fillSize x i) := by
    rw [h.dx,h.ax]
    exact FsRun.Read.remaining (Nat.le_of_lt (fillBounds gap).1)
  apply Cert.atPc h.pc
  slot_step ip20350a with [Direct.RandomRun.dec32,Direct.RandomRun.dec_value,cut]
  slot_step ip20350c with [shift]
  slot_step ip203510 with [Direct.Form.addLoad64,rd]
  · refine ⟨by decide,by decide,fun p a b => Records.input ?_⟩
    change 0x20d000 ≤ p.toNat at a
    change p.toNat < 0x20d000+8 at b
    unfold Records
    omega
  slot_step ip203517 with []
  slot_step ip20351a with []
  slot_step ip20351e with []
  slot_step ip203528 with []
  slot_step ip20352b with []
  slot_step ip20352e with [test]
  slot_step ip203532 with [h.cx]
  slot_step ip203535 with [Direct.UserMap.sub64,count]
  slot_step ip203538 with []
  refine .done ⟨⟨?_,?_,?_,?_,?_⟩,rfl,?_,?_,?_,h.ram⟩
  · simpa using h.sp
  · simpa using h.bp
  · simpa using h.bx
  · simpa using h.r14
  · intro j hj high
    simpa (disch := omega) using h.upper j hj high
  · simp [fillDest,kva,blockPa]
    first | rfl | (split <;> first | rfl | (split <;> first | rfl | contradiction))
  · simp
  · simp

end Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
