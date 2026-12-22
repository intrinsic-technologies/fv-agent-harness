import Kernel.Proofs.NetRunReady
import Kernel.Proofs.SlotStackEntry
import Kernel.Proofs.NetRunIndex

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s ret : Addr} {x y : View}

theorem keeps_pushed {rs ss : Regs} (h : KeepsRegs [0,1,4,5] rs ss) {j : Nat} (hj : j < 32)
    (k0 : j ≠ 0) (k1 : j ≠ 1) (k4 : j ≠ 4) (k5 : j ≠ 5) : ss[j] = rs[j] :=
  h j hj (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)

theorem txTail (ip : y.pc = 0x209491) (call : NetRun.Ready.Caller s ret x) (h : NetRun.Ready.Pushed s x y) :
    Cert 6 y (NetRun.Ready.Returned s ret x) := by
  apply Cert.atPc ip
  slot_step NetRun.Ready.ip209491 with []
  slot_step NetRun.Ready.ip209494 with []
  refine NetRun.Ready.online (next := 0x20949d) Kernel.Proofs.Direct.SlotModel.DwordCompare.ip209496 (by decide +kernel)
    rfl rfl ?_
  slot_step NetRun.Ready.ip20949d with [Direct.PrepCert.Form.setByte,Direct.PrepParams.byteWrite]
  refine NetRun.Ready.popRet NetRun.Ready.ip2094a0 NetRun.Ready.ip2094a1 call rfl
    ⟨by simp [h.sp],?_,h.mem⟩
  intro j hj kj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at kj
  have k0 : j ≠ 0 := fun e => kj (.inl e)
  have k1 : j ≠ 1 := fun e => kj (.inr (.inl e))
  have k4 : j ≠ 4 := fun e => kj (.inr (.inr (.inl e)))
  have k5 : j ≠ 5 := fun e => kj (.inr (.inr (.inr e)))
  simp [Ne.symm k0,Ne.symm k5]
  exact keeps_pushed h.keep hj k0 k1 k4 k5

theorem rxStartTail (ip : y.pc = 0x20969a) (_call : NetRun.Ready.Caller s ret x) (h : NetRun.Ready.Pushed s x y) :
    Cert 6 y (NetRun.Ready.AtTest s x) := by
  apply Cert.atPc ip
  slot_step NetRun.Ready.ip20969a with []
  refine NetRun.Rx.headWord (next := 0x2096a4) NetRun.Ready.ip20969d (by decide +kernel) rfl rfl ?_
  slot_step NetRun.Ready.ip2096a4 with [Direct.PrepCert.Form.extendByte,Direct.PrepParams.byteWrite,
    mergeGPR_32]
  slot_step NetRun.Ready.ip2096a7 with [Direct.PrepPci.shl32]
  slot_step NetRun.Ready.ip2096aa with [Direct.PrepPci.testEax]
  slot_step NetRun.Ready.ip2096af with [Direct.PrepCert.Form.setByte,Direct.PrepParams.byteWrite]
  apply Cert.done
  refine ⟨⟨by simp [h.sp],?_,h.mem⟩,rfl,?_⟩
  · intro j hj kj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at kj
    have k0 : j ≠ 0 := fun e => kj (.inl e)
    have k1 : j ≠ 1 := fun e => kj (.inr (.inl e))
    have k4 : j ≠ 4 := fun e => kj (.inr (.inr (.inl e)))
    have k5 : j ≠ 5 := fun e => kj (.inr (.inr (.inr e)))
    simp [Ne.symm k0,Ne.symm k1,Ne.symm k5]
    exact keeps_pushed h.keep hj k0 k1 k4 k5
  · let v := memLoad y.ram 0x62a9e8 16
    refine ⟨v.toNat,?_⟩
    simp only [Vector.getElem_set,↓reduceIte]
    have e : (v.setWidth 64).setWidth 8 = BitVec.ofNat 8 v.toNat := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat]
      omega
    exact congrArg (fun u : BitVec 8 => ((u.setWidth 32 <<< 4).setWidth 64)) e

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
stack_read Borrow.Poll.txTail
stack_read Borrow.Poll.rxStartTail
stack_read NetRun.Ready.rxGate
stack_read NetRun.Ready.rxOffline
stack_read NetRun.Ready.rxReturn

end Kernel.Proofs.Direct.SlotModel.StackCopy
