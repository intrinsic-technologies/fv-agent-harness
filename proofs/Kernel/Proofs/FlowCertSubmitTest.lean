import Kernel.Proofs.FlowCertSubmitCqSites
import Kernel.Proofs.NicExecGuard

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open NicExec

def SubmitRead (p : Addr) := p = 0x123ff62 ∨ p = 0x123ff64 ∨ p = 0x123ff65

structure SubmitInput (cmd : ByteArray) (m : Ram) : Prop where
  opcode : memLoad m 0x123ff62 8 = cmd[2]!.toBitVec
  direction : memLoad m 0x123ff64 8 = cmd[4]!.toBitVec
  width : memLoad m 0x123ff65 8 = cmd[5]!.toBitVec

structure SubmitBranch (pc : Addr) (x y : View) : Prop where
  ip : y.pc = pc
  regs : y.regs = x.regs
  ram : y.ram = x.ram

variable {x y : View} {m t : Ram} {cmd : ByteArray}

theorem submitByte {a : Addr} {b : UInt8} (byte : peek m a = some b) :
    memLoad m a 8 = b.toBitVec := by
  apply BusMemory.ValueAt.ram _ rfl
  intro i hi
  have eq : i = 0 := by omega
  subst i
  rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero _,byte]
  simp [storedByte]

theorem SubmitInput.ofBytes (h : Bytes m 0x123ff60 64 (fun i => cmd[i]!)) : SubmitInput cmd m :=
  ⟨submitByte (h 2 (by decide)),submitByte (h 4 (by decide)),submitByte (h 5 (by decide))⟩

theorem SubmitInput.frame (h : SubmitInput cmd m) (fr : Frame SubmitRead m t) : SubmitInput cmd t := by
  have byte {a : Addr} (ok : SubmitRead a) : memLoad t a 8 = memLoad m a 8 := by
    apply memLoad_congr
    intro i hi
    have eq : i = 0 := by omega
    subst i
    change (peek t (a + BitVec.ofNat 64 0)).getD 0 = (peek m (a + BitVec.ofNat 64 0)).getD 0
    rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero _,fr a ok]
  exact ⟨(byte (.inl rfl)).trans h.opcode,(byte (.inr (.inl rfl))).trans h.direction,
    (byte (.inr (.inr rfl))).trans h.width⟩

theorem submitTest (pc : x.pc = 0x209f53) :
    GuardCert 2 x (SubmitBranch (if x.regs[0].setWidth 32 = 0 then 0x209f7f else 0x209f57) x) := by
  apply GuardCert.atPc pc
  refine .issue ip209f53 rfl trivial (fun _ => .nil) (fun q => ?_)
  change GuardCert 1 ⟨0x209f55,x.regs,(testSpec (oracleBit q.oracle)
    (x.regs[0].setWidth 32) (x.regs[0].setWidth 32)).store x.flags,x.ram⟩ _
  refine GuardCert.jcc ip209f55 0x209f7f 0x209f57 (by decide +kernel)
    (by decide) (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  have zero (a : BitVec 32) (f : Bool) : condHolds 4 (testSpec f a a) = (a == 0) := by
    change (a &&& a == 0) = _
    rw [BitVec.and_self]
  simp only [StatusFlags.ofRFLAGS_store,zero,beq_iff_eq]

theorem submitOpcode (pc : x.pc = 0x209f57) (base : x.regs[14] = 0x123ff60)
    (opcode : BitVec 8) (op : memLoad x.ram 0x123ff62 8 = opcode) :
    GuardCert 2 x (SubmitBranch (if opcode = 3 then 0x209f5e else 0x209f77) x) := by
  apply GuardCert.atPc pc
  refine .issue ip209f57 rfl ?_ (fun _ => .nil) (fun _ => ?_)
  · change Inside Inputs (x.regs[14]+2) 1
    rw [base]
    direct_guard []
  change GuardCert 1 ⟨0x209f5c,x.regs,(cmpSpec (memLoad x.ram (x.regs[14]+2) 8) 3).store
    x.flags,x.ram⟩ _
  rw [base,show (0x123ff60 : Addr) + 2 = 0x123ff62 by decide,op]
  refine GuardCert.jcc ip209f5c 0x209f77 0x209f5e (by decide +kernel)
    (by decide) (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store]
  have ne : condHolds 5 (cmpSpec opcode 3) = true ↔ opcode ≠ 3 := by
    change (!(opcode - 3 == 0)) = true ↔ _
    simp only [Bool.not_eq_true',beq_eq_false_iff_ne]
    bv_kernel
  simp only [ne,ne_eq,ite_not]

end Kernel.Proofs.Direct.FlowCert
