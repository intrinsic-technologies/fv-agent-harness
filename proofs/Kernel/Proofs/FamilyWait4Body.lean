import Kernel.Proofs.FamilyWait4Sites
import Kernel.Proofs.FamilyWait4StackRule
import Kernel.Proofs.Loop
import Kernel.Proofs.PrepParamsBranches

namespace Kernel.Proofs.Direct.FamilyWait4
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {n : Nat} {x y : View} {Q : View → Prop} {pc s : Addr}

theorem atPc (eq : x.pc = pc) (p : Cert n ⟨pc,x.regs,x.flags,x.ram⟩ Q) : Cert n x Q := by
  rw [← eq] at p
  exact p

def Stack (s : Addr) : Prop := s = 0x123ff18 ∨ s = 0x123fec8 ∨ s = 0x123fea8

def pushRam (s : Addr) (x : View) : Ram :=
  memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore x.ram
    (s - 8) x.regs[5]) (s - 16) x.regs[15]) (s - 24) x.regs[14]) (s - 32) x.regs[13])
    (s - 40) x.regs[12]) (s - 48) x.regs[3]) (s - 64) x.regs[1]) (s - 72) x.regs[6]

structure Start (s : Addr) (x y : View) : Prop where
  pc : y.pc = 0x201c80
  sp : y.regs[4] = s - 88
  bp : y.regs[5] = s - 8
  bx : y.regs[3] = 0x20d4c0
  r13 : y.regs[13] = 0
  r14 : y.regs[14] = 0
  r9 : y.regs[9] = 0
  r12 : y.regs[12] = x.regs[7]
  r15 : y.regs[15] = x.regs[2]
  di : y.regs[7] = x.regs[7]
  si : y.regs[6] = x.regs[6]
  ram : y.ram = pushRam s x

theorem stackWs {q : Addr} {m : Nat} (lo : 0x1220000 ≤ q.toNat) (hi : q.toNat + m ≤ 0x1240000) :
    Inside Workspace q m :=
  ⟨by omega,by omega,fun _ a b => .inr (.inl ⟨by omega,by omega⟩)⟩

macro "stack_ws " "[" args:term,* "]" : tactic => `(tactic|
  (apply stackWs <;> first
    | decide
    | (simp only [$[$args:term],*]; decide)
    | (simp [$[$args:term],*,View.sp,View.reg,View.put,View.ea,AddrMode.tail,Disp.value,Disp.bytes,rmReg,srcReg,gprNumber,modrmRm,modrmReg,rexB,rexR]; done)
    | (simp [$[$args:term],*,View.sp,View.reg,View.put,View.ea,AddrMode.tail,Disp.value,Disp.bytes,rmReg,srcReg,gprNumber,modrmRm,modrmReg,rexB,rexR] <;> omega)))

macro "stack_bound " "[" args:term,* "]" : tactic => `(tactic|
  first
    | decide
    | (simp only [$[$args:term],*]; decide)
    | (simp [$[$args:term],*,View.sp,View.reg,View.put,View.ea,AddrMode.tail,Disp.value,Disp.bytes,rmReg,srcReg,gprNumber,modrmRm,modrmReg,rexB,rexR]; done)
    | (simp [$[$args:term],*,View.sp,View.reg,View.put,View.ea,AddrMode.tail,Disp.value,Disp.bytes,rmReg,srcReg,gprNumber,modrmRm,modrmReg,rexB,rexR] <;> omega))

macro "stack_issue " site:term:max " [" args:term,* "]" : tactic => `(tactic|
  (refine Cert.wait4Stack $site ?_ ?_ ⟨by decide +kernel,fun _ h => h⟩
     (fun _ => SlotModel.StackCopy.InStack.store ?_ ?_) (fun _ => ?_)
   · first | rfl | (direct_normalize; done) | (direct_regs [$[$args:term],*]; done)
   · stack_ws [$[$args:term],*]
   · stack_bound [$[$args:term],*]
   · stack_bound [$[$args:term],*]))

theorem prologue (stack : Stack s) (ip : x.pc = 0x201c50) (sp : x.regs[4] = s) :
    Cert 17 x (Start s x) := by
  apply atPc ip
  rcases stack with rfl | rfl | rfl <;>
  · stack_issue ip201c50 [sp]
    all_goals try direct_normalize
    direct_step ip201c51
    stack_issue ip201c54 [sp]
    all_goals try direct_regs [sp]
    stack_issue ip201c56 [sp]
    all_goals try direct_regs [sp]
    stack_issue ip201c58 [sp]
    all_goals try direct_regs [sp]
    stack_issue ip201c5a [sp]
    all_goals try direct_regs [sp]
    stack_issue ip201c5c [sp]
    all_goals try direct_normalize
    extra_step ip201c5d with [sp]
    stack_issue ip201c61 [sp]
    all_goals try direct_wide
    direct_step ip201c65
    direct_step ip201c68
    family_step ip201c6b with [sp]
    direct_step ip201c6e
    family_step ip201c73 with [sp]
    family_step ip201c76 with [sp]
    stack_issue ip201c79 [sp]
    all_goals try direct_wide
    direct_step ip201c7d
    apply Cert.done
    refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp [pushRam]

def slot (k : Nat) : Addr := 0x20d4c0 + BitVec.ofNat 64 (912 * k)

theorem slot_toNat {k : Nat} (hk : k < 16) : (slot k).toNat = 0x20d4c0 + 912 * k := by
  simp [slot,BitVec.toNat_add]
  omega

theorem slot_input {k off n : Nat} (hk : k < 16) (h : off + n ≤ 912) :
    Inside Inputs (slot k + BitVec.ofNat 64 off) n := by
  have e := slot_toNat hk
  have sum : (slot k + BitVec.ofNat 64 off).toNat = 0x20d4c0 + 912 * k + off := by
    rw [BitVec.toNat_add,e,BitVec.toNat_ofNat]
    omega
  unfold Inside
  rw [sum]
  refine ⟨by omega,by omega,fun p lo hi => .inl (.inl ⟨by omega,by omega⟩)⟩

variable {k : Nat}

theorem test32Zero (f : Bool) (v : BitVec 32) : condHolds 4#4 (testSpec f v v) = (v == 0) := by
  change (v &&& v == 0) = _
  rw [BitVec.and_self]

theorem jccFall {c : BitVec 4} {d : BitVec 8} (site : Site pc (Form.jcc c d)) (tgt fall : Addr)
    (hd : pc+2+d.signExtend 64 = tgt) (hf : pc+2 = fall) (low : tgt.toNat < 2^30)
    (ip : x.pc = pc) (cond : condHolds c (StatusFlags.ofRFLAGS x.flags) = false)
    (cont : Cert n {x with pc := fall} Q) : Cert (n+1) x Q :=
  Cert.jcc site tgt fall hd hf low ip (by rw [cond]; exact cont)

theorem jccTake {c : BitVec 4} {d : BitVec 8} (site : Site pc (Form.jcc c d)) (tgt fall : Addr)
    (hd : pc+2+d.signExtend 64 = tgt) (hf : pc+2 = fall) (low : tgt.toNat < 2^30)
    (ip : x.pc = pc) (cond : condHolds c (StatusFlags.ofRFLAGS x.flags) = true)
    (cont : Cert n {x with pc := tgt} Q) : Cert (n+1) x Q :=
  Cert.jcc site tgt fall hd hf low ip (by rw [cond]; exact cont)

theorem testState (hk : k < 16) (pc : y.pc = 0x201c80) (bx : y.regs[3] = slot k) :
    Cert 4 y (fun z => z.pc = (if memLoad y.ram (slot k) 32 = 0 then 0x201d00 else 0x201c88) ∧
      KeepsRegs [0,1] y.regs z.regs ∧ z.ram = y.ram ∧
      z.regs[1] = (memLoad y.ram (slot k) 32).setWidth 64 ∧ z.regs[0].setWidth 8 = 1) := by
  apply atPc pc
  direct_step ip201c80
  · rw [bx]
    simpa using slot_input (off := 0) (n := 4) hk (by omega)
  refine Cert.issue ip201c82 rfl trivial fun _ => ?_
  family_step ip201c84 with []
  direct_jcc ip201c86 to 0x201d00 else 0x201c88
  apply Cert.done
  refine ⟨?_,?_,rfl,?_,?_⟩
  · simp [bx,PrepCert.Form.immByte,PrepParams.byteWrite,View.put,View.reg,shortReg,
      opcodeReg,gprNumber,test32Zero]
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2,PrepCert.Form.immByte,PrepParams.byteWrite,View.put,
      View.reg,shortReg,opcodeReg,gprNumber]
  · simp [bx,PrepCert.Form.immByte,PrepParams.byteWrite,View.put,View.reg,shortReg,
      opcodeReg,gprNumber]
  · simp [PrepCert.Form.immByte,PrepParams.byteWrite,View.put,View.reg,shortReg,
      opcodeReg,gprNumber,PrepParams.low_byte]

theorem advance (hk : k < 16) (pc : y.pc = 0x201d00) (al : y.regs[0].setWidth 8 = 1)
    (bx : y.regs[3] = slot k) (r13 : y.regs[13] = BitVec.ofNat 64 k)
    (r14 : y.regs[14] = 0) :
    Cert 9 y (fun z => z.pc = (if k = 15 then 0x201d24 else 0x201c80) ∧
      z.regs[3] = slot (k+1) ∧ z.regs[13] = BitVec.ofNat 64 (k+1) ∧
      z.regs[14] = (if k = 15 then 1 else 0) ∧
      KeepsRegs [0,3,13,14] y.regs z.regs ∧ z.ram = y.ram) := by
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨
      k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  · apply atPc pc
    family_step ip201d00 with [al]
    refine jccFall ip201d02 0x201d24 0x201d04 (by decide) rfl (by decide) rfl
      (by simp; rfl) ?_
    direct_step ip201d04
    reg_step ip201d08 with [r13]
    family_step ip201d0c with [r13]
    reg_step ip201d10 with [bx]
    direct_step ip201d17
    direct_step ip201d1a
    direct_jcc32 ip201d1e to 0x201c80 else 0x201d24
    apply Cert.done
    refine ⟨?_,?_,?_,?_,?_,rfl⟩
    all_goals first
      | (simp [r14,slot]; done)
      | (simp [r14,slot]; decide)
      | (intro j hj keep
         simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at keep
         simp [Ne.symm keep.1,Ne.symm keep.2.1,Ne.symm keep.2.2.1,
           Ne.symm keep.2.2.2])

abbrev stateAt (m : Ram) (k : Nat) := memLoad m (slot k) 32
abbrev pidAt (m : Ram) (k : Nat) := memLoad m (slot k + 4) 32
abbrev parentAt (m : Ram) (k : Nat) := memLoad m (slot k + 8) 32

theorem ne32 (a b : BitVec 32) : condHolds 5#4 (cmpSpec a b) = !(a == b) := by
  have h := condHolds_5 (f := cmpSpec a b)
  rw [cmpSpec_ZF] at h
  exact h

theorem le32 (f : Bool) (v : BitVec 32) :
    condHolds 14#4 (testSpec f v v) = ((v == 0) || v.msb) := by
  have h := condHolds_14 (f := testSpec f v v)
  simp only [testSpec,andSpec,BitVec.and_self] at h
  simp only [testSpec,andSpec,BitVec.and_self]
  refine h.trans ?_
  cases v.msb <;> simp

variable {p : Addr}

theorem testParent (hk : k < 16) (pc : y.pc = 0x201c88) (bx : y.regs[3] = slot k)
    (r12 : y.regs[12] = p) (caller : Inside Inputs (p + 0x2b4) 4) :
    Cert 3 y (fun z =>
      z.pc = (if parentAt y.ram k = memLoad y.ram (p + 0x2b4) 32 then 0x201c95 else 0x201d00) ∧
      KeepsRegs [2] y.regs z.regs ∧ z.ram = y.ram) := by
  apply atPc pc
  direct_step ip201c88
  · rw [bx]
    simpa using slot_input (off := 8) (n := 4) hk (by omega)
  memcmp_family_step ip201c8b with [r12]
  · simpa [r12] using caller
  direct_jcc ip201c93 to 0x201d00 else 0x201c95
  apply Cert.done
  refine ⟨?_,?_,rfl⟩
  · simp only [parentAt] at *
    by_cases e : memLoad y.ram (slot k + 8) 32 = memLoad y.ram (p + 0x2b4) 32
    · rw [ne32]
      simp [bx]
    · rw [ne32]
      simp [bx]
  · intro j hj keep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at keep
    simp [Ne.symm keep]

theorem testTarget (pc : y.pc = 0x201c95) :
    Cert 2 y (fun z =>
      z.pc = (if (y.regs[6].setWidth 32 == 0 || (y.regs[6].setWidth 32).msb) then 0x201c9e
        else 0x201c99) ∧ z.regs = y.regs ∧ z.ram = y.ram) := by
  apply atPc pc
  family_step ip201c95 with []
  direct_jcc ip201c97 to 0x201c9e else 0x201c99
  apply Cert.done
  refine ⟨?_,rfl,rfl⟩
  dsimp only
  rw [le32]
  simp

theorem testPid (hk : k < 16) (pc : y.pc = 0x201c99) (bx : y.regs[3] = slot k) :
    Cert 2 y (fun z =>
      z.pc = (if pidAt y.ram k = y.regs[6].setWidth 32 then 0x201c9e else 0x201d00) ∧
      z.regs = y.regs ∧ z.ram = y.ram) := by
  apply atPc pc
  memcmp_family_step ip201c99 with [bx]
  · rw [bx]
    simpa using slot_input (off := 4) (n := 4) hk (by omega)
  direct_jcc ip201c9c to 0x201d00 else 0x201c9e
  apply Cert.done
  refine ⟨?_,rfl,rfl⟩
  simp only [pidAt] at *
  by_cases e : memLoad y.ram (slot k + 4) 32 = y.regs[6].setWidth 32
  · rw [ne32]
    simp
  · rw [ne32]
    simp

theorem markFound (pc : y.pc = 0x201c9e) :
    Cert 3 y (fun z =>
      z.pc = (if y.regs[1].setWidth 32 = 3 then 0x201ca9 else 0x201d00) ∧
      z.regs[9] = 1 ∧ KeepsRegs [9] y.regs z.regs ∧ z.ram = y.ram) := by
  apply atPc pc
  extra_step ip201c9e with []
  reg_step ip201ca4 with []
  all_goals try (exact trivial)
  refine Cert.jcc ip201ca7 0x201d00 0x201ca9 (by decide) (by decide) (by decide) ?ip ?_
  case ip => direct_regs [pc]
  apply Cert.done
  refine ⟨?_,?_,?_,?_⟩
  all_goals try direct_regs [pc]
  all_goals first
    | (by_cases e : y.regs[1].setWidth 32 = 3 <;> simp_all [ne32]; done)
    | (by_cases e : y.regs[1].setWidth 32 = 3
       · simp_all []
       · rw [ne32]; simpa using e)
    | (intro j hj keep
       simp only [List.mem_cons,List.not_mem_nil,or_false] at keep
       simp [Ne.symm keep])
    | simp

theorem stackIn (q : Addr) (lo : 0x1220000 ≤ q.toNat) (hi : q.toNat + 8 ≤ 0x1240000) :
    Inside Inputs q 8 :=
  ⟨by omega,by omega,fun _ a b => .inl (.inr (.inl ⟨by omega,by omega⟩))⟩

theorem epilogue {r : Addr} (stack : Stack s) (pc : y.pc = 0x201d45) (sp : y.regs[4] = s - 88)
    (ret : memLoad y.ram s 64 = r) (low : r.toNat < 2^30) :
    Cert 9 y (fun z => z.pc = r ∧ z.regs[4] = s + 8 ∧ z.regs[0] = y.regs[7] ∧
      z.regs[5] = memLoad y.ram (s - 8) 64 ∧ z.regs[15] = memLoad y.ram (s - 16) 64 ∧
      z.regs[14] = memLoad y.ram (s - 24) 64 ∧ z.regs[13] = memLoad y.ram (s - 32) 64 ∧
      z.regs[12] = memLoad y.ram (s - 40) 64 ∧ z.regs[3] = memLoad y.ram (s - 48) 64 ∧
      z.ram = y.ram) := by
  apply atPc pc
  rcases stack with rfl | rfl | rfl <;>
  · direct_step ip201d45
    direct_step ip201d48
    direct_step ip201d4c
    · direct_guard [sp]
    reg_step ip201d4d with [sp]
    · direct_guard [sp]
    reg_step ip201d4f with [sp]
    · direct_guard [sp]
    reg_step ip201d51 with [sp]
    · direct_guard [sp]
    reg_step ip201d53 with [sp]
    · direct_guard [sp]
    direct_step ip201d55
    · direct_guard [sp]
    refine Cert.retTo ip201d56 r low rfl ?_ ?_ ?_
    · simp [View.sp,View.reg]
      exact stackIn _ (by decide) (by decide)
    · simp [View.sp,View.reg]
      exact ret
    apply Cert.done
    refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,rfl⟩ <;> simp [View.sp,View.put,View.reg]

theorem slot_workspace {k off n : Nat} (hk : k < 16) (h : off + n ≤ 912) :
    Inside Workspace (slot k + BitVec.ofNat 64 off) n := by
  have e := slot_toNat hk
  have sum : (slot k + BitVec.ofNat 64 off).toNat = 0x20d4c0 + 912 * k + off := by
    rw [BitVec.toNat_add,e,BitVec.toNat_ofNat]
    omega
  unfold Inside
  rw [sum]
  refine ⟨by omega,by omega,fun p lo hi => .inl ⟨by omega,by omega⟩⟩

def freeRam (m : Ram) (k : Nat) : Ram :=
  memStore (memStore m (slot k) (0 : Addr)) (slot k + 8) (0 : BitVec 32)

theorem releaseQuiet (hk : k < 16) (pc : y.pc = 0x201ca9) (bx : y.regs[3] = slot k)
    (r15 : y.regs[15] = 0) (r14 : y.regs[14] = 0) :
    Cert 11 y (fun z => z.pc = 0x201d45 ∧ z.regs[7] = (pidAt y.ram k).setWidth 64 ∧
      z.regs[4] = y.regs[4] ∧ z.regs[5] = y.regs[5] ∧ z.ram = freeRam y.ram k) := by
  apply atPc pc
  reg_step ip201ca9 with [r15]
  refine jccTake ip201cac 0x201cea 0x201cae (by decide) rfl (by decide) rfl
    (by simp <;> rfl) ?_
  direct_step ip201cea
  · rw [bx]
    simpa using slot_input (off := 4) (n := 4) hk (by omega)
  direct_step ip201ced
  · rw [bx]
    simpa using slot_workspace (off := 0) (n := 8) hk (by omega)
  reg_step ip201cf4 with [Form.legacyStoreImm32,bx]
  · simpa using slot_workspace (off := 8) (n := 4) hk (by omega)
  direct_step ip201cfb
  direct_step ip201cfd
  family_step ip201d00 with []
  refine jccTake ip201d02 0x201d24 0x201d04 (by decide) rfl (by decide) rfl (by simp; rfl) ?_
  imm_family_step ip201d24 with [r14]
  refine jccTake ip201d28 0x201d45 0x201d2a (by decide) rfl (by decide) rfl (by simp; rfl) ?_
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_⟩ <;> simp [freeRam,pidAt]

abbrev scanRegs : List Nat := [0,1,2,3,9,13,14]

theorem keeps_mono {l l' : List Nat} {a b : Regs} (h : KeepsRegs l a b)
    (sub : ∀ j, j ∈ l → j ∈ l') : KeepsRegs l' a b :=
  fun j hj keep => h j hj (fun mem => keep (sub j mem))

structure Head (base : Regs) (m : Ram) (k : Nat) (found : Bool) (y : View) : Prop where
  pc : y.pc = 0x201c80
  bx : y.regs[3] = slot k
  r13 : y.regs[13] = BitVec.ofNat 64 k
  r14 : y.regs[14] = 0
  r9 : y.regs[9] = if found then 1 else 0
  keep : KeepsRegs scanRegs base y.regs
  ram : y.ram = m

def callerPid (m : Ram) (p : Addr) : BitVec 32 := memLoad m (p + 0x2b4) 32
def anyPid (si : Addr) : Bool := si.setWidth 32 == 0 || (si.setWidth 32).msb

def Selected (m : Ram) (p si : Addr) (k : Nat) : Prop :=
  stateAt m k ≠ 0 ∧ parentAt m k = callerPid m p ∧
    (anyPid si = true ∨ pidAt m k = si.setWidth 32)

instance (m : Ram) (p si : Addr) (k : Nat) : Decidable (Selected m p si k) := by
  unfold Selected
  infer_instance

structure Zombie (base : Regs) (m : Ram) (k : Nat) (y : View) : Prop where
  pc : y.pc = 0x201ca9
  bx : y.regs[3] = slot k
  r14 : y.regs[14] = 0
  r9 : y.regs[9] = 1
  keep : KeepsRegs scanRegs base y.regs
  ram : y.ram = m

structure Ended (base : Regs) (m : Ram) (found : Bool) (y : View) : Prop where
  pc : y.pc = 0x201d24
  r14 : y.regs[14] = 1
  r9 : y.regs[9] = if found then 1 else 0
  keep : KeepsRegs scanRegs base y.regs
  ram : y.ram = m

def slotCost (m : Ram) (p si : Addr) (k : Nat) : Nat :=
  if stateAt m k = 0 then 13
  else if parentAt m k ≠ callerPid m p then 16
  else if anyPid si = true then (if stateAt m k = 3 then 12 else 21)
  else if pidAt m k ≠ si.setWidth 32 then 20
  else (if stateAt m k = 3 then 14 else 23)

theorem sub_scan {l : List Nat} (h : ∀ j, j ∈ l → j ∈ scanRegs) {a b : Regs}
    (k : KeepsRegs l a b) : KeepsRegs scanRegs a b := keeps_mono k h

theorem slotTail {base : Regs} {m : Ram} (hk : k < 16) (f : Bool) (pc : y.pc = 0x201d00)
    (al : y.regs[0].setWidth 8 = 1) (bx : y.regs[3] = slot k)
    (r13 : y.regs[13] = BitVec.ofNat 64 k) (r14 : y.regs[14] = 0)
    (r9 : y.regs[9] = if f then 1 else 0) (keep : KeepsRegs scanRegs base y.regs)
    (ram : y.ram = m) :
    Cert 9 y (fun w => if k = 15 then Ended base m f w else Head base m (k+1) f w) := by
  refine (advance hk pc al bx r13 r14).weaken ?_
  rintro w ⟨wpc,wbx,w13,w14,wkeep,wram⟩
  have kw : KeepsRegs scanRegs base w.regs :=
    keep.trans (sub_scan (by intro j hj; simp at hj ⊢; omega) wkeep)
  have w9 : w.regs[9] = if f then 1 else 0 := (wkeep 9 (by decide) (by decide)).trans r9
  by_cases last : k = 15
  · rw [ite_eq_left last] at wpc w14 ⊢
    exact ⟨wpc,w14,w9,kw,wram.trans ram⟩
  · rw [ite_eq_right last] at wpc w14 ⊢
    exact ⟨wpc,wbx,w13,w14,w9,kw,wram.trans ram⟩

variable {base : Regs} {m : Ram} {si : Addr} {found : Bool} {z w : View}

theorem narrow (v : BitVec 32) : (v.setWidth 64).setWidth 32 = v := by
  first
    | simp
    | (apply BitVec.eq_of_toNat_eq
       have := v.isLt
       simp [BitVec.toNat_setWidth]
       omega)

structure Mid (base : Regs) (m : Ram) (k : Nat) (found : Bool) (y : View) : Prop where
  bx : y.regs[3] = slot k
  r13 : y.regs[13] = BitVec.ofNat 64 k
  r14 : y.regs[14] = 0
  r9 : y.regs[9] = if found then 1 else 0
  al : y.regs[0].setWidth 8 = 1
  cx : y.regs[1] = (stateAt m k).setWidth 64
  keep : KeepsRegs scanRegs base y.regs
  ram : y.ram = m

theorem Mid.carry (h : Mid base m k found y) (kz : KeepsRegs [2] y.regs z.regs)
    (ram : z.ram = y.ram) : Mid base m k found z :=
  ⟨(kz 3 (by decide) (by decide)).trans h.bx,(kz 13 (by decide) (by decide)).trans h.r13,
    (kz 14 (by decide) (by decide)).trans h.r14,(kz 9 (by decide) (by decide)).trans h.r9,
    by rw [kz 0 (by decide) (by decide)]; exact h.al,(kz 1 (by decide) (by decide)).trans h.cx,
    h.keep.trans (sub_scan (by intro j hj; simp at hj ⊢; omega) kz),ram.trans h.ram⟩

theorem Mid.same (h : Mid base m k found y) (e : z.regs = y.regs) (ram : z.ram = y.ram) :
    Mid base m k found z :=
  h.carry (fun j _ _ => by rw [e]) ram

theorem Mid.mark (h : Mid base m k found y) (kz : KeepsRegs [9] y.regs z.regs)
    (r9 : z.regs[9] = 1) (ram : z.ram = y.ram) : Mid base m k true z :=
  ⟨(kz 3 (by decide) (by decide)).trans h.bx,(kz 13 (by decide) (by decide)).trans h.r13,
    (kz 14 (by decide) (by decide)).trans h.r14,by rw [r9]; rfl,
    by rw [kz 0 (by decide) (by decide)]; exact h.al,(kz 1 (by decide) (by decide)).trans h.cx,
    h.keep.trans (sub_scan (by intro j hj; simp at hj ⊢; omega) kz),ram.trans h.ram⟩

theorem stateStep (hk : k < 16) (h : Head base m k found y) :
    Cert 4 y (fun z => z.pc = (if stateAt m k = 0 then 0x201d00 else 0x201c88) ∧
      Mid base m k found z) :=
  (testState hk h.pc h.bx).weaken fun z ⟨zpc,zk,zram,z1,z0⟩ => by
    rw [h.ram] at zpc z1
    exact ⟨zpc,(zk 3 (by decide) (by decide)).trans h.bx,(zk 13 (by decide) (by decide)).trans h.r13,
      (zk 14 (by decide) (by decide)).trans h.r14,(zk 9 (by decide) (by decide)).trans h.r9,z0,z1,
      h.keep.trans (sub_scan (by intro j hj; simp at hj ⊢; omega) zk),zram.trans h.ram⟩

theorem parentStep (hk : k < 16) (h : Mid base m k found y) (pc : y.pc = 0x201c88)
    (r12 : base[12] = p) (caller : Inside Inputs (p + 0x2b4) 4) :
    Cert 3 y (fun z => z.pc = (if parentAt m k = callerPid m p then 0x201c95 else 0x201d00) ∧
      Mid base m k found z) :=
  (testParent hk pc h.bx ((h.keep 12 (by decide) (by decide)).trans r12) caller).weaken
    fun z ⟨zpc,zk,zram⟩ => by
      rw [h.ram] at zpc
      exact ⟨zpc,h.carry zk zram⟩

theorem targetStep (h : Mid base m k found y) (pc : y.pc = 0x201c95) (si6 : base[6] = si) :
    Cert 2 y (fun z => z.pc = (if anyPid si = true then 0x201c9e else 0x201c99) ∧
      Mid base m k found z) :=
  (testTarget pc).weaken fun z ⟨zpc,zr,zram⟩ => by
    have y6 : y.regs[6] = si := (h.keep 6 (by decide) (by decide)).trans si6
    refine ⟨?_,h.same zr zram⟩
    rw [zpc,y6]
    rfl

theorem pidStep (hk : k < 16) (h : Mid base m k found y) (pc : y.pc = 0x201c99)
    (si6 : base[6] = si) :
    Cert 2 y (fun z => z.pc = (if pidAt m k = si.setWidth 32 then 0x201c9e else 0x201d00) ∧
      Mid base m k found z) :=
  (testPid hk pc h.bx).weaken fun z ⟨zpc,zr,zram⟩ => by
    have y6 : y.regs[6] = si := (h.keep 6 (by decide) (by decide)).trans si6
    rw [h.ram,y6] at zpc
    exact ⟨zpc,h.same zr zram⟩

theorem foundStep (h : Mid base m k found y) (pc : y.pc = 0x201c9e) :
    Cert 3 y (fun z => z.pc = (if stateAt m k = 3 then 0x201ca9 else 0x201d00) ∧
      Mid base m k true z) :=
  (markFound pc).weaken fun z ⟨zpc,z9,zk,zram⟩ => by
    rw [h.cx,narrow] at zpc
    exact ⟨zpc,h.mark zk z9 zram⟩

theorem tailStep (hk : k < 16) (h : Mid base m k found y) (pc : y.pc = 0x201d00) :
    Cert 9 y (fun w => if k = 15 then Ended base m found w else Head base m (k+1) found w) :=
  slotTail hk found pc h.al h.bx h.r13 h.r14 h.r9 h.keep h.ram

theorem Mid.zombie (h : Mid base m k true y) (pc : y.pc = 0x201ca9) : Zombie base m k y :=
  ⟨pc,h.bx,h.r14,by rw [h.r9]; rfl,h.keep,h.ram⟩

def Next (base : Regs) (m : Ram) (p si : Addr) (k : Nat) (found : Bool) (w : View) : Prop :=
  if Selected m p si k ∧ stateAt m k = 3 then Zombie base m k w
  else if k = 15 then Ended base m (found || decide (Selected m p si k)) w
  else Head base m (k+1) (found || decide (Selected m p si k)) w

theorem next_skip (nsel : ¬ Selected m p si k)
    (hw : if k = 15 then Ended base m found w else Head base m (k+1) found w) :
    Next base m p si k found w := by
  unfold Next
  rw [ite_eq_right (fun c => nsel c.1),decide_eq_false nsel,Bool.or_false]
  exact hw

theorem next_live (sel : Selected m p si k) (live : ¬ stateAt m k = 3)
    (hw : if k = 15 then Ended base m true w else Head base m (k+1) true w) :
    Next base m p si k found w := by
  unfold Next
  rw [ite_eq_right (fun c => live c.2),decide_eq_true sel,Bool.or_true]
  exact hw

theorem next_zombie (sel : Selected m p si k) (z3 : stateAt m k = 3) (hz : Zombie base m k w) :
    Next base m p si k found w := by
  unfold Next
  rw [ite_eq_left ⟨sel,z3⟩]
  exact hz

theorem slotStep (hk : k < 16) (h : Head base m k found y) (r12 : base[12] = p)
    (si6 : base[6] = si) (caller : Inside Inputs (p + 0x2b4) 4) :
    Cert (slotCost m p si k) y (Next base m p si k found) := by
  unfold slotCost
  by_cases s0 : stateAt m k = 0
  · rw [ite_eq_left s0]
    refine Cert.bind (m := 9) (stateStep hk h) fun z ⟨zpc,zm⟩ => ?_
    rw [ite_eq_left s0] at zpc
    exact (tailStep hk zm zpc).weaken fun w hw => next_skip (fun sel => sel.1 s0) hw
  rw [ite_eq_right s0]
  by_cases par : parentAt m k ≠ callerPid m p
  · rw [ite_eq_left par]
    refine Cert.bind (m := 12) (stateStep hk h) fun z ⟨zpc,zm⟩ => ?_
    rw [ite_eq_right s0] at zpc
    refine Cert.bind (m := 9) (parentStep hk zm zpc r12 caller) fun z ⟨zpc,zm⟩ => ?_
    rw [ite_eq_right par] at zpc
    exact (tailStep hk zm zpc).weaken fun w hw => next_skip (fun sel => par sel.2.1) hw
  rw [ite_eq_right par]
  have pe : parentAt m k = callerPid m p := Decidable.of_not_not par
  by_cases any : anyPid si = true
  · rw [ite_eq_left any]
    have sel : Selected m p si k := ⟨s0,pe,.inl any⟩
    by_cases z3 : stateAt m k = 3
    · rw [ite_eq_left z3]
      refine Cert.bind (m := 8) (stateStep hk h) fun z ⟨zpc,zm⟩ => ?_
      rw [ite_eq_right s0] at zpc
      refine Cert.bind (m := 5) (parentStep hk zm zpc r12 caller) fun z ⟨zpc,zm⟩ => ?_
      rw [ite_eq_left pe] at zpc
      refine Cert.bind (m := 3) (targetStep zm zpc si6) fun z ⟨zpc,zm⟩ => ?_
      rw [ite_eq_left any] at zpc
      refine (foundStep zm zpc).weaken fun w ⟨wpc,wm⟩ => ?_
      rw [ite_eq_left z3] at wpc
      exact next_zombie sel z3 (wm.zombie wpc)
    · rw [ite_eq_right z3]
      refine Cert.bind (m := 17) (stateStep hk h) fun z ⟨zpc,zm⟩ => ?_
      rw [ite_eq_right s0] at zpc
      refine Cert.bind (m := 14) (parentStep hk zm zpc r12 caller) fun z ⟨zpc,zm⟩ => ?_
      rw [ite_eq_left pe] at zpc
      refine Cert.bind (m := 12) (targetStep zm zpc si6) fun z ⟨zpc,zm⟩ => ?_
      rw [ite_eq_left any] at zpc
      refine Cert.bind (m := 9) (foundStep zm zpc) fun z ⟨zpc,zm⟩ => ?_
      rw [ite_eq_right z3] at zpc
      exact (tailStep hk zm zpc).weaken fun w hw => next_live sel z3 hw
  rw [ite_eq_right any]
  by_cases pd : pidAt m k ≠ si.setWidth 32
  · rw [ite_eq_left pd]
    have nsel : ¬ Selected m p si k := fun sel => sel.2.2.elim any pd
    refine Cert.bind (m := 16) (stateStep hk h) fun z ⟨zpc,zm⟩ => ?_
    rw [ite_eq_right s0] at zpc
    refine Cert.bind (m := 13) (parentStep hk zm zpc r12 caller) fun z ⟨zpc,zm⟩ => ?_
    rw [ite_eq_left pe] at zpc
    refine Cert.bind (m := 11) (targetStep zm zpc si6) fun z ⟨zpc,zm⟩ => ?_
    rw [ite_eq_right any] at zpc
    refine Cert.bind (m := 9) (pidStep hk zm zpc si6) fun z ⟨zpc,zm⟩ => ?_
    rw [ite_eq_right pd] at zpc
    exact (tailStep hk zm zpc).weaken fun w hw => next_skip nsel hw
  rw [ite_eq_right pd]
  have pe2 : pidAt m k = si.setWidth 32 := Decidable.of_not_not pd
  have sel : Selected m p si k := ⟨s0,pe,.inr pe2⟩
  by_cases z3 : stateAt m k = 3
  · rw [ite_eq_left z3]
    refine Cert.bind (m := 10) (stateStep hk h) fun z ⟨zpc,zm⟩ => ?_
    rw [ite_eq_right s0] at zpc
    refine Cert.bind (m := 7) (parentStep hk zm zpc r12 caller) fun z ⟨zpc,zm⟩ => ?_
    rw [ite_eq_left pe] at zpc
    refine Cert.bind (m := 5) (targetStep zm zpc si6) fun z ⟨zpc,zm⟩ => ?_
    rw [ite_eq_right any] at zpc
    refine Cert.bind (m := 3) (pidStep hk zm zpc si6) fun z ⟨zpc,zm⟩ => ?_
    rw [ite_eq_left pe2] at zpc
    refine (foundStep zm zpc).weaken fun w ⟨wpc,wm⟩ => ?_
    rw [ite_eq_left z3] at wpc
    exact next_zombie sel z3 (wm.zombie wpc)
  · rw [ite_eq_right z3]
    refine Cert.bind (m := 19) (stateStep hk h) fun z ⟨zpc,zm⟩ => ?_
    rw [ite_eq_right s0] at zpc
    refine Cert.bind (m := 16) (parentStep hk zm zpc r12 caller) fun z ⟨zpc,zm⟩ => ?_
    rw [ite_eq_left pe] at zpc
    refine Cert.bind (m := 14) (targetStep zm zpc si6) fun z ⟨zpc,zm⟩ => ?_
    rw [ite_eq_right any] at zpc
    refine Cert.bind (m := 12) (pidStep hk zm zpc si6) fun z ⟨zpc,zm⟩ => ?_
    rw [ite_eq_left pe2] at zpc
    refine Cert.bind (m := 9) (foundStep zm zpc) fun z ⟨zpc,zm⟩ => ?_
    rw [ite_eq_right z3] at zpc
    exact (tailStep hk zm zpc).weaken fun w hw => next_live sel z3 hw

def loopCost (m : Ram) (p si : Addr) : Nat → Nat → Nat
  | 0, _ => 0
  | left+1, k => slotCost m p si k +
      (if Selected m p si k ∧ stateAt m k = 3 then 0 else loopCost m p si left (k+1))

def Scan (base : Regs) (m : Ram) (p si : Addr) : Nat → Nat → Bool → View → Prop
  | 0, _, found => Ended base m found
  | left+1, k, found => fun w =>
      if Selected m p si k ∧ stateAt m k = 3 then Zombie base m k w
      else Scan base m p si left (k+1) (found || decide (Selected m p si k)) w

theorem loop (r12 : base[12] = p) (si6 : base[6] = si) (caller : Inside Inputs (p + 0x2b4) 4)
    (left : Nat) : ∀ k found y, left + 1 + k = 16 → Head base m k found y →
      Cert (loopCost m p si (left+1) k) y (Scan base m p si (left+1) k found) := by
  induction left with
  | zero =>
    intro k found y hk h
    have k15 : k = 15 := by omega
    subst k15
    have step := slotStep (by omega) h r12 si6 caller
    by_cases c : Selected m p si 15 ∧ stateAt m 15 = 3
    · change Cert (slotCost m p si 15 + (if Selected m p si 15 ∧ stateAt m 15 = 3 then 0 else 0))
        y (fun w => if Selected m p si 15 ∧ stateAt m 15 = 3 then Zombie base m 15 w
          else Ended base m (found || decide (Selected m p si 15)) w)
      rw [ite_eq_left c]
      refine step.weaken fun w hw => ?_
      unfold Next at hw
      rw [ite_eq_left c] at hw ⊢
      exact hw
    · change Cert (slotCost m p si 15 + (if Selected m p si 15 ∧ stateAt m 15 = 3 then 0 else 0))
        y (fun w => if Selected m p si 15 ∧ stateAt m 15 = 3 then Zombie base m 15 w
          else Ended base m (found || decide (Selected m p si 15)) w)
      rw [ite_eq_right c]
      refine step.weaken fun w hw => ?_
      unfold Next at hw
      rw [ite_eq_right c,ite_eq_left rfl] at hw
      rw [ite_eq_right c]
      exact hw
  | succ left ih =>
    intro k found y hk h
    have step := slotStep (by omega) h r12 si6 caller
    have k15 : k ≠ 15 := by omega
    change Cert (slotCost m p si k + (if Selected m p si k ∧ stateAt m k = 3 then 0
        else loopCost m p si (left+1) (k+1))) y
      (fun w => if Selected m p si k ∧ stateAt m k = 3 then Zombie base m k w
        else Scan base m p si (left+1) (k+1) (found || decide (Selected m p si k)) w)
    by_cases c : Selected m p si k ∧ stateAt m k = 3
    · rw [ite_eq_left c]
      refine step.weaken fun w hw => ?_
      unfold Next at hw
      rw [ite_eq_left c] at hw ⊢
      exact hw
    · rw [ite_eq_right c]
      refine Cert.bind step fun z hz => ?_
      unfold Next at hz
      rw [ite_eq_right c,ite_eq_right k15] at hz
      exact (ih (k+1) _ z (by omega) hz).weaken fun w hw => by rw [ite_eq_right c]; exact hw

theorem Start.head (st : Start s x y) : Head y.regs y.ram 0 false y :=
  ⟨st.pc,by rw [st.bx]; first | rfl | decide | simp [slot],by rw [st.r13]; rfl,st.r14,
    by rw [st.r9]; rfl,KeepsRegs.refl _ _,rfl⟩

theorem scan (h : Head base m 0 false y) (r12 : base[12] = p) (si6 : base[6] = si)
    (caller : Inside Inputs (p + 0x2b4) 4) :
    Cert (loopCost m p si 16 0) y (Scan base m p si 16 0 false) :=
  loop r12 si6 caller 15 0 false y rfl h

end Kernel.Proofs.Direct.FamilyWait4
