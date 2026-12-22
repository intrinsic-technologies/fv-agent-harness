import Kernel.Proofs.ProcRecoveryScanStart
import Kernel.Proofs.ProcRecoveryScanExitSites

namespace Kernel.Proofs.Direct.ProcRecovery.Scan
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure End (s info : Addr) (bad : Bool) (x : View) : Prop where
  pc : x.pc = 0x206150
  sp : x.regs[4] = s+32
  bp : x.regs[5] = s+144
  error : x.regs[3] = negEnoexec
  dest : x.regs[0] = info
  dil : x.regs[7].setWidth 8 = if bad then 1 else 0

structure Bottom (s src info : Addr) (n : BitVec 16) (i : Nat) (bad : Bool) (x : View) : Prop
    extends Cursor s src info n i x where
  pc : x.pc = 0x20612c
  dest : x.regs[0] = info
  code : (x.regs[1].setWidth 8 &&& 3#8 == 0#8) = !bad

def successor (s src info : Addr) (n : BitVec 16) (i : Nat) (x : View) :=
  if i+1 = n.toNat then End s info false x else Head s src info n (i+1) x

variable {s src info : Addr} {x y : View} {i : Nat} {n : BitVec 16} {bad : Bool}

theorem status (a : Bottom s src info n i bad x) :
    Cert 2 x (fun y => y.pc = (if bad then 0x206150 else 0x206131) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc a.pc
  reg_step ip20612c with [PrepCert.Form.testByte]
  direct_jcc ip20612f to 0x206150 else 0x206131
  apply Cert.done
  refine ⟨?_,rfl,rfl⟩
  change (if (!(x.regs[1].setWidth 8 &&& 3#8 == 0#8)) then _ else _) = _
  rw [a.code,Bool.not_not]

theorem fail (a : Bottom s src info n i true x) :
    Cert 2 x (fun y => End s info true y ∧ y.ram = x.ram) := by
  refine (status a).weaken ?_
  rintro y ⟨pc,regs,mem⟩
  exact ⟨⟨pc,by rw [regs]; exact a.sp,by rw [regs]; exact a.bp,
    by rw [regs]; exact a.error,by rw [regs]; exact a.dest,by rw [regs]; exact a.dil⟩,mem⟩

theorem more (n : BitVec 16) (i : Nat) (hi : i < n.toNat) :
    setccSpec (condHolds 2#4 (cmpSpec (bump (i+1)) (n.setWidth 64))) =
      if i+1 = n.toNat then 0 else 1 := by
  change setccSpec (condHolds 2 (cmpSpec (bump (i+1)) (n.setWidth 64))) = _
  have bound := n.isLt
  have index : (bump (i+1)).toNat = i+1 := addr_nat (by omega)
  have count : (n.setWidth 64).toNat = n.toNat := by
    rw [BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by omega)]
  simp only [condHolds_2,cmpSpec_CF,setccSpec,decide_eq_true_eq,index,count]
  split <;> split <;> first | rfl | omega

theorem again (n : BitVec 16) (i : Nat) (hi : i < n.toNat) (small : n.toNat ≤ 16) :
    condHolds 5#4 (cmpSpec (-n.setWidth 64 + bump (i+1) + 1#64) 1#64) =
      decide (i+1 ≠ n.toNat) := by
  have eq := loop_step_cmp_iff (i := i) (rem' := n.toNat - (i+1)) small (by omega)
  have ext : n.setWidth 64 = BitVec.ofNat 64 n.toNat := by
    rw [BitVec.ofNat_toNat]
  change condHolds 5 (cmpSpec (-n.setWidth 64 + bump (i+1) + 1) 1) = _
  rw [BitVec.sub_eq_add_neg,show (0 : Addr) + -BitVec.ofNat 64 n.toNat =
    -BitVec.ofNat 64 n.toNat from BitVec.zero_add _] at eq
  rw [condHolds_5,cmpSpec_ZF,ext,bump]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.not_eq_true',beq_eq_false_iff_ne,decide_eq_true_eq]
  exact not_congr (eq.trans (by omega))

theorem increment (a : Cursor s src info n i x) (ip : x.pc = 0x206131)
    (dest : x.regs[0] = info) (hi : i < n.toNat) (small : n.toNat ≤ 16) :
    Cert 8 x (fun y => successor s src info n i y ∧ y.ram = x.ram) := by
  have cmp := again n i hi small
  have flag := more n i hi
  have row : phAt i + 56#64 = phAt (i+1) := phdr_next_eq i
  apply Cert.atPc ip
  byte_step ip206131 with [a.index,a.len]
  reg_step ip206134 with [PrepCert.Form.setByteX,PrepParams.byteWrite,flag]
  direct_step ip206138
  reg_step ip20613c with [a.row,a.neg,a.index,row]
  reg_step ip206140 with [Form.inc64]
  reg_step ip206143 with [bump_next]
  direct_step ip206146
  direct_jcc32 ip20614a to 0x20608e else 0x206150
  apply Cert.done
  refine ⟨?_,rfl⟩
  unfold successor
  split
  · rename_i last
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · simp only [cmp]
      simp [last]
    · simpa using a.sp
    · simpa using a.bp
    · simpa using a.error
    · simpa using dest
    · simp [setWidth8_mergeGPR8,last]
  · rename_i left
    refine ⟨⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩,?_,?_⟩
    · simpa using a.sp
    · simpa using a.bp
    · simpa using a.error
    · simpa using a.r13
    · simpa using a.r15
    · simp [setWidth8_mergeGPR8]
    · simpa using a.len
    · simpa using a.neg
    · simp
    · simp [a.index,bump_next]
    · simp [cmp,left]
    · simpa using dest

theorem advance (a : Bottom s src info n i false x) (hi : i < n.toNat)
    (small : n.toNat ≤ 16) :
    Cert 10 x (fun y => successor s src info n i y ∧ y.ram = x.ram) := by
  refine (status a).bind (m := 8) ?_
  rintro y ⟨pc,regs,mem⟩
  have c : Cursor s src info n i y := by
    obtain ⟨⟨sp,bp,bx,r13,r15⟩,dil,len,neg,row,index⟩ := a.toCursor
    constructor
    · constructor <;> rw [regs] <;> assumption
    all_goals rw [regs]; assumption
  refine (increment c pc (by rw [regs]; exact a.dest) hi small).weaken ?_
  rintro z ⟨b,m⟩
  exact ⟨b,m.trans mem⟩

end Kernel.Proofs.Direct.ProcRecovery.Scan
