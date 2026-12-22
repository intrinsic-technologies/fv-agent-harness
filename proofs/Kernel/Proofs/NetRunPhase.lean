import Kernel.Proofs.NetRunPhaseSites
import Kernel.Proofs.RunServiceDriver

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Rx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.RunService (counter phaseHit)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y : View} {h : Nat} {word : BitVec 32}

def wanted (h : Nat) : BitVec 8 := if counter h &&& 0x100 = 0 then 1 else 0

def statusBit (word : BitVec 32) : BitVec 8 := ((word >>> 24) &&& 1).setWidth 8

theorem test (h : Nat) (af : Bool) :
    setccSpec (condHolds 4#4 (testSpec af ((BitVec.ofNat 16 h).setWidth 32) 0x100#32)) = wanted h := by
  change (if (counter h &&& 0x100 == 0) then 1 else 0) = _
  simp only [beq_iff_eq,wanted]

theorem mismatch (h : Nat) (word : BitVec 32) (af : Bool) :
    condHolds 5 (xorSpec af (statusBit word) (wanted h)).2 = true ↔ ¬ phaseHit h word := by
  change (!(statusBit word ^^^ wanted h == 0)) = true ↔ ¬ (statusBit word ^^^ wanted h = 0)
  simp

structure Compared (h : Nat) (word : BitVec 32) (x y : View) : Prop where
  pc : y.pc = 0x209725
  ne : condHolds 5 (StatusFlags.ofRFLAGS y.flags) = true ↔ ¬ phaseHit h word
  keep : KeepsRegs [0,1] x.regs y.regs
  mem : y.ram = x.ram

theorem compare (ip : x.pc = 0x209715) (count : x.regs[0].setWidth 32 = counter h)
    (sample : x.regs[1].setWidth 32 = word) : Cert 5 x (Compared h word x) := by
  apply Cert.atPc ip
  slot_step ip209715 with [Direct.PrepPci.testEax,count]
  slot_step ip20971a with [Direct.PrepCert.Form.setByte,Direct.PrepParams.byteWrite,
    StatusFlags.ofRFLAGS_store]
  slot_step ip20971d with [Direct.FsRecovery.Inode.shr32,sample]
  slot_step ip209720 with [Direct.PrepMap.and32Imm8]
  slot_step ip209723 with [xorBytes,Direct.PrepParams.byteAlu,Direct.PrepParams.low_byte]
  apply Cert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · rw [StatusFlags.ofRFLAGS_store,test]
    exact mismatch h word _
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]

def again : Addr := 0xfffffffffffffff5

structure Branch (h : Nat) (word : BitVec 32) (x y : View) : Prop where
  hit : phaseHit h word → y.pc = 0x209732
  miss : ¬ phaseHit h word → y.pc = 0x20988f
  rax : y.regs[0] = again
  keep : KeepsRegs [0,1] x.regs y.regs
  mem : y.ram = x.ram

theorem branch (ip : x.pc = 0x209715) (count : x.regs[0].setWidth 32 = counter h)
    (sample : x.regs[1].setWidth 32 = word) : Cert 7 x (Branch h word x) := by
  refine (compare ip count sample).bind (m := 2) ?_
  intro z chk
  apply Cert.atPc chk.pc
  refine Cert.issue ip209725 rfl trivial fun _ => ?_
  change Cert 1 ⟨0x20972c,Vector.set z.regs 0 again,z.flags,z.ram⟩ _
  refine Cert.jcc32 ip20972c 0x20988f 0x209732 rfl rfl (by decide) rfl ?_
  apply Cert.done
  refine ⟨?_,?_,Vector.getElem_set_self (by decide),chk.keep.trans ?_,chk.mem⟩
  · intro hit
    exact ite_eq_right (fun ne => chk.ne.mp ne hit)
  · intro miss
    exact ite_eq_left (chk.ne.mpr miss)
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1]

end Kernel.Proofs.Direct.SlotModel.NetRun.Rx
