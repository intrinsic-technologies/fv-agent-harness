import Kernel.Proofs.NetRunTxSites
import Kernel.Proofs.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Send
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y : View}

abbrev Fits (len : Addr) := 54 ≤ len.toNat ∧ len.toNat ≤ 1514

theorem size_pc (n : Addr) :
    (if condHolds 2 (cmpSpec (n + 0xfffffffffffffa15) 0xfffffffffffffa4b)
      then (0x2095b8 : Addr) else 0x2094ee) =
    if Fits n then 0x2094ee else 0x2095b8 := by
  have test : condHolds 2 (cmpSpec (n + 0xfffffffffffffa15) 0xfffffffffffffa4b) = true ↔
      ¬ Fits n := by
    change decide ((n+0xfffffffffffffa15).toNat < 18446744073709550155) = true ↔ _
    rw [decide_eq_true_eq,BitVec.toNat_add]
    change (n.toNat + 18446744073709550101) % 2^64 < 18446744073709550155 ↔ _
    unfold Fits
    omega
  simp only [test,ite_not]

structure Sized (x y : View) : Prop where
  pc : y.pc = if Fits x.regs[2] then 0x2094ee else 0x2095b8
  invalid : y.regs[0] = 0xffffffffffffffea
  len : y.regs[3] = x.regs[2]
  keep : KeepsRegs [0,1,3] x.regs y.regs
  ram : y.ram = x.ram

theorem checkLength (ip : x.pc = 0x2094d0) : Cert 5 x (Sized x) := by
  apply Cert.atPc ip
  slot_step ip2094d0 with []
  slot_step ip2094d3 with []
  slot_step ip2094da with []
  slot_step ip2094e1 with []
  refine Cert.jcc32 ip2094e8 0x2095b8 0x2094ee rfl rfl (by decide) rfl (.done ?_)
  refine ⟨?_,by simp,by simp,?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store]
    exact size_pc x.regs[2]
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2.1,Ne.symm keep.2.2]

theorem copy_pc (af : Bool) (v : Addr) :
    (if condHolds 5 (testSpec af v v) then (0x2095b8 : Addr) else 0x209511) =
      if v = 0 then 0x209511 else 0x2095b8 := by
  change (if (!(v &&& v == 0)) then 0x2095b8 else 0x209511) = _
  rw [BitVec.and_self]
  by_cases eq : v = 0
  · subst v; rfl
  · rw [beq_eq_false_iff_ne.mpr eq,ite_eq_right eq]
    rfl

structure Copied (x y : View) : Prop where
  pc : y.pc = if x.regs[0] = 0 then 0x209511 else 0x2095b8
  fault : y.regs[0] = 0xfffffffffffffff2
  keep : KeepsRegs [0,1] x.regs y.regs
  ram : y.ram = x.ram

theorem checkCopy (ip : x.pc = 0x2094fe) : Cert 4 x (Copied x) := by
  apply Cert.atPc ip
  slot_step ip2094fe with []
  slot_step ip209501 with []
  slot_step ip209508 with []
  refine Cert.jcc32 ip20950b 0x2095b8 0x209511 rfl rfl (by decide) rfl (.done ?_)
  refine ⟨?_,by simp,?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store]
    exact copy_pc _ x.regs[0]
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]

structure AtFilter (x y : View) : Prop where
  pc : y.pc = 0x20951e
  cfg : y.regs[7] = 0x62a9c0
  ptr : y.regs[6] = 0x1620000
  len : y.regs[2] = x.regs[3]
  keep : KeepsRegs [2,6,7] x.regs y.regs
  ram : y.ram = x.ram

theorem setupFilter (ip : x.pc = 0x209511) : Cert 3 x (AtFilter x) := by
  apply Cert.atPc ip
  slot_step ip209511 with []
  slot_step ip209516 with []
  slot_step ip20951b with []
  apply Cert.done
  refine ⟨rfl,by simp,by simp,by simp,?_,rfl⟩
  intro j hj keep
  simp at keep
  simp [Ne.symm keep.1,Ne.symm keep.2.1,Ne.symm keep.2.2]

end Kernel.Proofs.Direct.SlotModel.NetRun.Send
