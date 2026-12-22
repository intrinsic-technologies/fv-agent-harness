import Kernel.Proofs.NicAdminCheckSites
import Kernel.Proofs.NicExecGuard

namespace Kernel.Proofs.Direct.NicAdmin.Check
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open NicExec (GuardCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y : View} {a : Addr} {h : Nat}

structure Step (dest : Addr) (x y : View) : Prop where
  pc : y.pc = dest
  regs : KeepsRegs [0] x.regs y.regs
  ram : y.ram = x.ram

theorem neFlag {n : Nat} (a b : BitVec n) :
    condHolds 5#4 (cmpSpec a b) = !(a == b) := neq_branch a b

theorem same_id (v : BitVec 16) (hh : h < 13) :
    (BitVec.ofNat 32 h = v.setWidth 32) ↔ v = BitVec.ofNat 16 h := by
  constructor
  · intro eq
    have e := congrArg (BitVec.setWidth 16) eq.symm
    simpa [BitVec.setWidth_ofNat_of_le] using e
  · rintro rfl
    rw [BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)]

theorem same_owner (v : BitVec 8) : (1#32 = v.setWidth 32) ↔ v = 1 := by
  constructor
  · intro eq
    have e := congrArg (BitVec.setWidth 8) eq.symm
    simpa using e
  · rintro rfl
    rfl

theorem ident (ip : x.pc = 0x209eef) (si : x.regs[6] = a) (buf : Inside Inputs a 64)
    (tag : x.regs[8].setWidth 32 = BitVec.ofNat 32 h) (hh : h < 13) :
    GuardCert 3 x (Step (if memLoad x.ram a 16 = BitVec.ofNat 16 h then
      0x209ef7 else 0x209f16) x) := by
  apply GuardCert.atPc ip
  guard_step ip209eef with [FsRecovery.Form16.read16,FsRecovery.Form16.halfword,si]
  · simpa using buf.sub 0 2 (by decide)
  guard_step ip209ef2 with [PrepMap.cmpReg32X]
  refine GuardCert.jcc ip209ef5 0x209f16 0x209ef7 (by decide) (by decide) (by decide) rfl ?_
  refine GuardCert.done ⟨?_,?_,rfl⟩
  · simp [StatusFlags.ofRFLAGS_store,neFlag,tag,same_id _ hh]
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne]

theorem owner (ip : x.pc = 0x209ef7) (si : x.regs[6] = a) (buf : Inside Inputs a 64)
    (bx : x.regs[3].setWidth 32 = 1) :
    GuardCert 3 x (Step (if memLoad x.ram (a+3) 8 = 1 then 0x209eff else 0x209f16) x) := by
  apply GuardCert.atPc ip
  guard_step ip209ef7 with [Form.read8,si]
  · exact buf.sub 3 1 (by decide)
  guard_step ip209efb with [PrepMap.cmpReg32]
  refine GuardCert.jcc ip209efd 0x209f16 0x209eff (by decide) (by decide) (by decide) rfl ?_
  refine GuardCert.done ⟨?_,?_,rfl⟩
  · simp [StatusFlags.ofRFLAGS_store,neFlag,bx,same_owner]
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne]

theorem status (ip : x.pc = 0x209eff) (si : x.regs[6] = a) (buf : Inside Inputs a 64) :
    GuardCert 3 x (fun y => Step (if memLoad x.ram (a+2) 8 = 0 then
      0x209f0a else 0x209f18) x y ∧ y.regs[0] = 0) := by
  apply GuardCert.atPc ip
  guard_step ip209eff with [ProcRecovery.Magic.cmpByte,si]
  · exact buf.sub 2 1 (by decide)
  guard_step ip209f03 with [Form.imm32]
  refine GuardCert.jcc ip209f08 0x209f18 0x209f0a (by decide) (by decide) (by decide) rfl ?_
  refine GuardCert.done ⟨⟨?_,?_,rfl⟩,by simp⟩
  · simp [StatusFlags.ofRFLAGS_store,neFlag]
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne]

end Kernel.Proofs.Direct.NicAdmin.Check
