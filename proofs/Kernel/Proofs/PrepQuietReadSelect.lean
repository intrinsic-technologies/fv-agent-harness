import Kernel.Proofs.PrepQuietReadSites
import Kernel.Proofs.PrepQuietReadExtra
import Kernel.Proofs.PrepParamsBranches
import Kernel.Proofs.FsRecoveryForkBody

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.FsRecovery.Fork (dec_index triple ref_addr)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000

variable {x : View} {j : Nat}

theorem compute_address (hj : j < 128) (pc : x.pc = 0x20255d)
    (index : x.regs[6] = BitVec.ofNat 64 (j+1)) :
    Cert 3 x (fun y => y.pc = 0x20256b ∧
      y.regs[12] = openFileAddr KernelLinkMap.pinned j ∧
      KeepsRegs [0,6,12] x.regs y.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  slot_step ip20255d with [Direct.RandomRun.dec32,Direct.RandomRun.dec_value,index]
  slot_step ip20255f with [dec_index j hj,triple]
  slot_step ip202563 with [dec_index j hj,triple,ref_addr]
  apply Cert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · simp
  · intro i hi free
    simp at free
    simp [Ne.symm free.1,Ne.symm free.2.1,Ne.symm free.2.2]

theorem valid_tail (pc : x.pc = 0x20256b) :
    Cert 4 x (fun y => y.pc = 0x202579 ∧
      KeepsRegs [0,6] x.regs y.regs ∧ y.ram = x.ram) := by
  have one (af : Bool) : condHolds 4 (testSpec af 1#8 1#8) = false := rfl
  apply Cert.atPc pc
  slot_step ip20256b with [PrepCert.Form.immByteX,Direct.PrepParams.byteWrite]
  slot_step ip20256e with []
  slot_step ip202570 with [PrepCert.Form.testBytesX,Direct.PrepParams.low_byte]
  refine Cert.jcc32 ip202573 0x202686 0x202579 (by decide) rfl (by decide) rfl ?_
  apply Cert.done
  refine ⟨?_,?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store,one,Bool.false_eq_true,ite_false]
    rfl
  · intro i hi free
    simp at free
    simp [Ne.symm free.1,Ne.symm free.2]

theorem select (hj : j < 128) (pc : x.pc = 0x20255d)
    (index : x.regs[6] = BitVec.ofNat 64 (j+1)) :
    Cert 7 x (fun y => y.pc = 0x202579 ∧
      y.regs[12] = openFileAddr KernelLinkMap.pinned j ∧
      KeepsRegs [0,6,12] x.regs y.regs ∧ y.ram = x.ram) := by
  refine Cert.bind (m := 4) (compute_address hj pc index) ?_
  rintro y ⟨ip,addr,regs,ram⟩
  refine (valid_tail ip).weaken ?_
  rintro z ⟨out,kept,mem⟩
  refine ⟨out,(kept 12 (by decide) (by decide)).trans addr,?_,mem.trans ram⟩
  intro i hi free
  exact (kept i hi (by simp at free ⊢; omega)).trans (regs i hi free)

end Kernel.Proofs.Direct.SlotModel.SysRead
