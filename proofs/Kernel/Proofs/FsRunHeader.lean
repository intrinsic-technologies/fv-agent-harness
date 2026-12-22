import Kernel.Proofs.FsRunProbe
import Kernel.Proofs.FsRunXor
import Kernel.Proofs.FsRunInstall

namespace Kernel.Proofs.Direct.FsRun.Create
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {x : View} {p j : Nat} {a : Addr}

theorem header (pc : x.pc = 0x20244e) (hi : p < 16)
    (off : x.regs[11] = delta p) (counters : x.regs[1] = 0x100000001) :
    Cert 7 x (fun y => y.pc = 0x202480 ∧ y.regs[11] = 0x211d60 ∧ y.regs[14] = 0 ∧
      KeepsRegs [3,11,14] x.regs y.regs ∧ y.ram = writeHeader x.ram (pipeAddr lm p)) := by
  have := pipe_nat hi
  have area : Inside Workspace (pipeAddr lm p) 20 :=
    ⟨by omega,by omega,fun b l u => .inl ⟨by omega,by omega⟩⟩
  have four : delta p + 0x212964#64 = pipeAddr lm p + 4 := by
    rw [← pipe_address,BitVec.add_assoc]; rfl
  have twelve : delta p + 0x21296c#64 = pipeAddr lm p + 12 := by
    rw [← pipe_address,BitVec.add_assoc]; rfl
  apply Cert.atPc pc
  reg_step ip20244e with [off,pipe_address]
  reg_step ip202455 with [Form.legacyStoreImm32]
  · simpa using area.sub 0 4 (by decide)
  reg_step ip20245b with [Form.store64,off,four,counters]
  · exact area.sub 4 8 (by decide)
  reg_step ip202462 with [Form.storeImm,off,twelve]
  · exact area.sub 12 8 (by decide)
  reg_step ip20246d with [Form.imm32X]
  reg_step ip202473 with [PrepCert.Form.xor32X]
  direct_step ip202476
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · simp
  · simp
  · intro j hj free
    simp at free
    obtain ⟨u,v,w⟩ := free
    simp [Ne.symm u,Ne.symm v,Ne.symm w]

theorem low32 (j : Nat) : (bump j).setWidth 32 = BitVec.ofNat 32 j := by
  simp [bump]

theorem save_reader (pc : x.pc = 0x2024be) (ptr : x.regs[7] = a)
    (area : Inside Workspace a 4) (idx : x.regs[3] = bump j) :
    Cert 4 x (fun y => y.pc = 0x2024d0 ∧ y.regs[11] = 0x211d60 ∧ y.regs[14] = 0 ∧
      KeepsRegs [11,14] x.regs y.regs ∧ y.ram = memStore x.ram a (BitVec.ofNat 32 j)) := by
  apply Cert.atPc pc
  reg_step ip2024be with [Form.store32,ptr,idx,low32]
  · exact area
  reg_step ip2024c0 with [Form.imm32X]
  reg_step ip2024c6 with [PrepCert.Form.xor32X]
  direct_step ip2024c9
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · simp
  · simp
  · intro k hk free
    simp at free
    simp [Ne.symm free.1,Ne.symm free.2]

theorem save_writer (pc : x.pc = 0x202423) (ptr : x.regs[6] = a)
    (area : Inside Workspace a 4) (idx : x.regs[3] = bump j) (zero : x.regs[10] = 0) :
    Cert 4 x (fun y => y.pc = 0x202512 ∧ y.regs[0] = 0 ∧
      KeepsRegs [0] x.regs y.regs ∧ y.ram = memStore x.ram a (BitVec.ofNat 32 j)) := by
  apply Cert.atPc pc
  reg_step ip202423 with [Form.store32,ptr,idx,low32]
  · exact area
  reg_step ip202425 with [PrepMap.test32X,zero]
  direct_jcc32 ip202428 to 0x202510 else 0x20242e
  reg_step ip202510 with [Form.xor32]
  apply Cert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · simp
  · intro k hk free
    simp at free
    simp [Ne.symm free]

end Kernel.Proofs.Direct.FsRun.Create
