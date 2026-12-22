import Kernel.Proofs.FamilyVectorsPollNet
import Kernel.Proofs.FamilyVectorsPollNicStack

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {t : Addr} {k : Nat} {x y z : View}

theorem netOn (pc : y.pc = 0x2087ab) (on : canNet y.ram ≠ 0) :
    Cert 2 y (fun z => z.pc = 0x2087b4 ∧ z.regs = y.regs ∧ z.ram = y.ram) := by
  have hc : memLoad y.ram 0x20d4d0#64 32 = canNet y.ram := rfl
  apply Cert.atPc pc
  slot_step ip2087ab with [Direct.ProcessRun.cmpDword,hc]
  · exact (proc_inside 0 (off := 0x2c0) (k := 4) (by decide)).mono fun _ => Workspace.input
  refine Cert.jcc ip2087b2 0x208760 0x2087b4 (by decide) rfl (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  simp [StatusFlags.ofRFLAGS_store,cmp_eq]
  exact on

theorem Head.toNic (h : Head t k y) (st : Stack t) (hk : k < 32)
    (proc : y.regs[14] = Schedule.procAddr 0) (isnet : fdWord t k y.ram = 0x400)
    (on : canNet y.ram ≠ 0) :
    Cert ((4+3)+(3+2)) y (fun z => z.pc = 0x2087b4 ∧ KeepsRegs [0,1,2,3] y.regs z.regs ∧
      z.ram = y.ram) := by
  have pos : (fdWord t k y.ram).msb = false := by rw [isnet]; rfl
  have common : Cert (4+3) y (fun z => z.pc = 0x20879d ∧ KeepsRegs [0,1,2,3] y.regs z.regs ∧
      z.ram = y.ram) := by
    refine (h.fetch st hk).bind fun z1 f => ?_
    refine (f.classify h st hk pos).weaken fun z2 c => ⟨?_,?_,?_⟩
    · rw [c.pc,ite_eq_left isnet]
    · exact (keeps f.keep (by decide)).trans (keeps c.keep (by decide))
    · exact c.ram
  refine (common.bind fun z2 q => ?_)
  have proc2 : z2.regs[14] = Schedule.procAddr 0 := (q.2.1 14 (by decide) (by decide)).trans proc
  refine (netCheck (i := 0) q.1 proc2).bind fun z3 r => ?_
  have pc3 : z3.pc = 0x2087ab := by rw [r.1,ite_eq_left rfl]
  have on3 : canNet z3.ram ≠ 0 := by rw [r.2.2,q.2.2]; exact on
  refine (netOn pc3 on3).weaken fun z s => ⟨s.1,?_,?_⟩
  · exact (q.2.1.trans (keeps r.2.1 (by decide))).trans (same_regs s.2.1)
  · rw [s.2.2,r.2.2,q.2.2]

theorem afterRx (pc : y.pc = 0x2087b9) :
    Cert 4 y (fun z => z.pc = 0x2087c5 ∧ z.regs[13] = y.regs[14] ∧
      KeepsRegs [13,14] y.regs z.regs ∧ z.ram = y.ram) := by
  apply Cert.atPc pc
  slot_step ip2087b9 with []
  slot_step ip2087bc with [Direct.PrepCert.Form.xor32X]
  slot_step ip2087bf with [Direct.PrepMap.test32]
  slot_step ip2087c1 with [Direct.PrepCert.Form.setByteX,Direct.PrepParams.byteWrite]
  refine .done ⟨rfl,?_,?_,rfl⟩
  · simp
  · intro j hj kj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at kj
    have k13 : j ≠ 13 := fun e => kj (.inl e)
    have k14 : j ≠ 14 := fun e => kj (.inr e)
    simp [Ne.symm k13,Ne.symm k14]

theorem afterTx (st : Stack t) (pc : y.pc = 0x2087ca) (bp : y.regs[5] = t - 8) :
    Cert 7 y (fun z => z.pc = 0x208760 ∧ z.regs[14] = y.regs[13] ∧
      z.regs[13] = memLoad y.ram (t-80) 64 ∧ KeepsRegs [1,13,14] y.regs z.regs ∧ z.ram = y.ram) := by
  have a : t - 8#64 + 0xffffffffffffffb8#64 = t-80#64 := by
    simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  apply Cert.atPc pc
  slot_step ip2087ca with [Direct.PrepMap.lea32X]
  slot_step ip2087ce with [Direct.PrepMap.test32]
  slot_step ip2087d0 with [Direct.PrepMap.cmov32X]
  slot_step ip2087d4 with []
  slot_step ip2087d7 with [bp,a]
  · exact (st.inside 80 8 (by decide) (by decide)).mono fun _ hp => hp.input
  slot_step ip2087db with [Direct.IngressFilter.and32]
  refine Cert.jump ip2087dd 0x208760 (by decide +kernel) (by decide) rfl ?_
  refine .done ⟨rfl,?_,?_,?_,rfl⟩
  · simp
  · simp
  · intro j hj kj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at kj
    have k1 : j ≠ 1 := fun e => kj (.inl e)
    have k13 : j ≠ 13 := fun e => kj (.inr (.inl e))
    have k14 : j ≠ 14 := fun e => kj (.inr (.inr e))
    simp [Ne.symm k1,Ne.symm k13,Ne.symm k14]

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
stack_read Borrow.Poll.Head.toNic
stack_read Borrow.Poll.afterRx
stack_read Borrow.Poll.afterTx

end Kernel.Proofs.Direct.SlotModel.StackCopy
