import Kernel.Proofs.ProcRecoveryLoadEnter

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure Selected (i : Fin 16) (s info : Addr) (j : Nat) (x y : View) : Prop
    extends Base i s y where
  pc : y.pc = if phType x.ram (phAt j) = 1 then 0x2062f5 else 0x2064f3
  status : y.regs[0] = 4
  offset : y.regs[1] = bump (56*j)
  infoReg : y.regs[2] = info
  index : y.regs[6] = bump j
  mem : y.ram = x.ram

structure Bottom (i : Fin 16) (s info : Addr) (j : Nat) (y : View) : Prop
    extends Base i s y where
  pc : y.pc = 0x2064f3
  status : (y.regs[0].setWidth 8 &&& 3#8 == 0#8) = true
  infoReg : y.regs[2] = info
  index : y.regs[6] = bump j

variable {i : Fin 16} {s src info : Addr} {x y z : View} {j n : Nat}

theorem rowArea (hi : j < 16) : Inside Inputs (phAt j) 56 := by
  have pos : (phAt j).toNat = 0x6295c0 + 56 * j := phdr0_toNat_eq hi
  exact ⟨by omega,by omega,fun _ l u => .inl (.inl ⟨by omega,by omega⟩)⟩

theorem classify (h : Head i s info j x) (hi : j < 16) :
    Cert 4 x (Selected i s info j x) := by
  have offset := rowOffset hi
  have base : bump (56*j) + 0x6295c0#64 = phAt j := phdr_base_comm j
  have cmp (v : BitVec 32) : condHolds 5#4 (cmpSpec v 1#32) = !(v == 1#32) := by
    change condHolds 5 (cmpSpec v 1) = !(v == 1)
    rw [condHolds_5,cmpSpec_ZF]
  apply Cert.atPc h.pc
  reg_step ip2062e0 with [imul32Imm8,UserMap.imul_value,h.index,offset]
  direct_step ip2062e3
  reg_step ip2062e8 with [ProcessRun.cmpDword,base]
  · simpa [bump] using (rowArea hi).sub 0 4 (by decide)
  direct_jcc32 ip2062ef to 0x2064f3 else 0x2062f5
  apply Cert.done
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,?_,rfl⟩
  · simpa using h.sp
  · simpa using h.bp
  · simpa using h.proc
  · by_cases eq : memLoad x.ram (phAt j) 32 = 1#32 <;> simp [cmp,phType,eq]
  · simp
  · simp
  · simpa using h.infoReg
  · simpa using h.index

theorem Selected.skip (h : Selected i s info j x y) (k : phType x.ram (phAt j) ≠ 1) :
    Bottom i s info j y :=
  ⟨h.toBase,by rw [h.pc,ite_eq_right k],by rw [h.status]; decide,h.infoReg,h.index⟩

theorem nextFlag (hi : j < n) (small : n ≤ 16) :
    condHolds 2#4 (cmpSpec (bump (j+1)) ((BitVec.ofNat 32 n).setWidth 64)) =
      decide (j+1 < n) := by
  have index : (bump (j+1)).toNat = j+1 := addr_nat (by omega)
  have count : ((BitVec.ofNat 32 n).setWidth 64).toNat = n := by
    rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  change decide ((bump (j+1)).toNat < ((BitVec.ofNat 32 n).setWidth 64).toNat) = _
  rw [index,count]

def successor (i : Fin 16) (s info : Addr) (j n : Nat) (z : View) :=
  if j+1 < n then Head i s info (j+1) z else z.pc = 0x206506 ∧ z.regs[4] = s-112

theorem advance (h : Caller i s src info x) (b : Bottom i s info j y)
    (count : memLoad y.ram (info+16#64) 32 = BitVec.ofNat 32 n) (hi : j < n) (small : n ≤ 16) :
    Cert 6 y (fun z => successor i s info j n z ∧ z.ram = y.ram) := by
  have ok (af : Bool) : condHolds 5#4 (testSpec af (y.regs[0].setWidth 8) 3#8) = false := by
    change (!(y.regs[0].setWidth 8 &&& 3#8 == 0#8)) = false
    rw [b.status]
    rfl
  have more := nextFlag hi small
  apply Cert.atPc b.pc
  reg_step ip2064f3 with [PrepPci.testAl]
  direct_jcc ip2064f5 to 0x20650a else 0x2064f7
  refine Cert.atPc (pc := 0x2064f7) ?_ ?_
  · apply ite_eq_right
    exact Bool.eq_false_iff.mp (ok _)
  reg_step ip2064f7 with [b.index,bump_next]
  reg_step ip2064fa with [Form.load32,b.infoReg,count]
  · exact h.header.sub 16 4 (by decide)
  reg_step ip2064fd with [Form.cmp64]
  direct_jcc32 ip206500 to 0x2062e0 else 0x206506
  apply Cert.done
  refine ⟨?_,rfl⟩
  unfold successor
  split
  · rename_i next
    refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩
    · simpa using b.sp
    · simpa using b.bp
    · simpa using b.proc
    · simp [more,next]
    · simp
    · simpa using b.infoReg
  · rename_i last
    exact ⟨by simp [more,last],by simpa using b.sp⟩

end Kernel.Proofs.Direct.ProcRecovery.Load
