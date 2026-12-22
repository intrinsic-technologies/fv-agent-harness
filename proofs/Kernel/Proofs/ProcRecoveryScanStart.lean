import Kernel.Proofs.ProcRecoveryValidateBoot
import Kernel.Proofs.ProcRecoveryScanStartSites

namespace Kernel.Proofs.Direct.ProcRecovery.Scan
open X86 X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Base (s src info : Addr) (x : View) : Prop where
  sp : x.regs[4] = s+32
  bp : x.regs[5] = s+144
  error : x.regs[3] = negEnoexec
  r13 : x.regs[13] = info
  r15 : x.regs[15] = src

structure Cursor (s src info : Addr) (n : BitVec 16) (i : Nat) (x : View) : Prop
    extends Base s src info x where
  dil : x.regs[7].setWidth 8 = 1
  len : x.regs[6] = n.setWidth 64
  neg : x.regs[8] = -n.setWidth 64
  row : x.regs[12] = phAt i
  index : x.regs[14] = bump (i+1)

structure Head (s src info : Addr) (n : BitVec 16) (i : Nat) (x : View) : Prop
    extends Cursor s src info n i x where
  pc : x.pc = 0x20608e
  dest : x.regs[0] = info

structure Counted (s src info entry : Addr) (n : BitVec 16) (m : Ram) (x : View) : Prop
    extends Base s src info x where
  pc : x.pc = 0x206052
  dil : x.regs[7].setWidth 8 = 1
  nreg : x.regs[14] = n.setWidth 64
  mem : x.ram = memStore m (s+72) entry

def first (s entry : Addr) (n : BitVec 16) (m : Ram) :=
  memStore (memStore (memStore m (s+72) entry) (s+88) 0#64) (s+40) (n.setWidth 64)

def startMem (s src entry : Addr) (n : BitVec 16) (m : Ram) :=
  memStore (memStore (memStore (memStore (memStore
    (first s entry n m) (s+80) 0#64) (s+96) 0#32) (s+32) src)
    (s+56) (n.setWidth 64)) (s+64) (-n.setWidth 64)

structure Seed (s src info entry : Addr) (n : BitVec 16) (m : Ram) (x : View) : Prop
    extends Cursor s src info n 0 x where
  pc : x.pc = 0x206072
  mem : x.ram = first s entry n m

variable {s ret src info entry : Addr} {x y : View} {m : Ram} {n : BitVec 16}

theorem tested (n : BitVec 16) (nz : 1 ≤ n.toNat) (af : Bool) :
    condHolds 4#4 (testSpec af n n) = false ∧ condHolds 5#4 (testSpec af n n) = true := by
  have h : n ≠ 0#16 := by intro bad; rw [bad] at nz; exact (by decide : ¬ 1 ≤ (0#16).toNat) nz
  change (n &&& n == 0#16) = false ∧ (!(n &&& n == 0#16)) = true
  rw [BitVec.and_self,beq_eq_false_iff_ne.mpr h]
  exact ⟨rfl,rfl⟩

theorem test (h : Validate.Caller s ret src info x) (a : Validate.Ready s src info x y) :
    Cert 4 y (Counted s src info y.regs[0] (Count.value y.ram) y.ram) := by
  have nz : 1 ≤ (Count.value y.ram).toNat := ((Header.all_iff _).mp a.magic).2 |>
    (Count.accepted_iff _).mp |> And.left
  have zero (af : Bool) := (tested _ nz af).1
  have nonzero (af : Bool) := (tested _ nz af).2
  apply Cert.atPc a.pc
  wide_step ip206040
  · simp [a.bp,BitVec.add_assoc]; exact h.localArea.sub 72 8 (by decide)
  reg_step ip206044 with [test16X,a.count]
  reg_step ip206048 with [PrepCert.Form.setByteX,PrepParams.byteWrite,nonzero]
  direct_jcc32 ip20604c to 0x20617b else 0x206052
  apply Cert.done
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · simpa using a.sp
  · simpa using a.bp
  · simpa using a.error
  · simpa using a.r13
  · simpa using a.r15
  · simp [zero]
  · simp [setWidth8_mergeGPR8,setccSpec]
  · simpa using a.count
  · simp [a.bp,BitVec.add_assoc]

theorem counters (h : Validate.Caller s ret src info x)
    (a : Counted s src info entry n m y) : Cert 8 y (Seed s src info entry n m) := by
  apply Cert.atPc a.pc
  direct_step ip206052
  wide_step ip206054
  · simp [a.bp,BitVec.add_assoc]; exact h.localArea.sub 88 8 (by decide)
  wide_step ip206058
  · simp [a.bp,BitVec.add_assoc]; exact h.localArea.sub 40 8 (by decide)
  reg_step ip20605c with [movzx16X,a.nreg,Form.xor_self]
  direct_step ip206060
  reg_step ip206063 with [neg64,neg_value]
  extra_step ip206066 with []
  extra_step ip20606c with []
  apply Cert.done
  refine ⟨⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩,rfl,?_⟩
  · simpa using a.sp
  · simpa using a.bp
  · simpa using a.error
  · simpa using a.r13
  · simpa using a.r15
  · simpa using a.dil
  · simp
  · simp
  · simp [phAt,elfPhdrsAddr]
  · simp [bump]
  · simp [first,a.mem,a.bp,BitVec.add_assoc]

theorem locals (h : Validate.Caller s ret src info x)
    (a : Seed s src info entry n m y) :
    Cert 7 y (fun z => Head s src info n 0 z ∧ z.ram = startMem s src entry n m) := by
  apply Cert.atPc a.pc
  direct_step ip206072
  wide_step ip206074
  · simp [a.bp,BitVec.add_assoc]; exact h.localArea.sub 80 8 (by decide)
  reg_step ip206078 with [FsRecovery.Fork.storeImm32,Form.xor_self]
  · simp [a.bp,BitVec.add_assoc]; exact h.localArea.sub 96 4 (by decide)
  direct_step ip20607f
  wide_step ip206082
  · simp [a.bp,BitVec.add_assoc]; exact h.localArea.sub 32 8 (by decide)
  wide_step ip206086
  · simp [a.bp,BitVec.add_assoc]; exact h.localArea.sub 56 8 (by decide)
  wide_step ip20608a
  · simp [a.bp,BitVec.add_assoc]; exact h.localArea.sub 64 8 (by decide)
  apply Cert.done
  refine ⟨⟨⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩,rfl,?_⟩,?_⟩
  · simpa using a.sp
  · simpa using a.bp
  · simpa using a.error
  · simpa using a.r13
  · simpa using a.r15
  · simpa using a.dil
  · simpa using a.len
  · simpa using a.neg
  · simpa using a.row
  · simpa using a.index
  · simpa using a.r13
  · simp [startMem,a.mem,a.bp,a.len,a.neg,a.r15,BitVec.add_assoc]

theorem start (h : Validate.Caller s ret src info x) (a : Validate.Ready s src info x y) :
    Cert 19 y (fun z => Head s src info (Count.value y.ram) 0 z ∧
      z.ram = startMem s src y.regs[0] (Count.value y.ram) y.ram) := by
  refine (test h a).bind (m := 15) fun _ b => ?_
  exact (counters h b).bind (m := 7) fun _ c => locals h c

end Kernel.Proofs.Direct.ProcRecovery.Scan
