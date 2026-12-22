import Kernel.Proofs.NetRunPhaseSites
import Kernel.Proofs.NetRunRxPoll

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Rx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y : View} {h : Nat}

theorem headReadable (n : Nat) (small : n ≤ 2) : Inside Inputs 0x62a9e8 n := by
  refine ⟨?_,by decide,?_⟩
  · change 0x62a9e8 + n ≤ 2^30
    omega
  intro p lo hi
  change 0x62a9e8 ≤ p.toNat at lo
  change p.toNat < 0x62a9e8 + n at hi
  exact .inl (.inl (by omega))

theorem headWord {n : Nat} {Q : View → Prop} {pc next : Addr} {d : BitVec 32}
    (site : Site pc (Direct.FsRecovery.Form16.read16 0 (.rip d)))
    (addr : pc + 7 + d.signExtend 64 = 0x62a9e8#64) (succ : pc + 7 = next)
    (ip : x.pc = pc)
    (cont : Cert n ⟨next,Vector.set x.regs 0 ((memLoad x.ram 0x62a9e8#64 16).setWidth 64),
      x.flags,x.ram⟩ Q) : Cert (n+1) x Q := by
  refine .issue site ip ?_ fun _ => ?_
  · change Inside Inputs (x.pc+7+d.signExtend 64) 2
    rw [ip,addr]
    exact headReadable 2 (by decide)
  · change Cert n ⟨x.pc+7,Vector.set x.regs 0
      ((memLoad x.ram (x.pc+7+d.signExtend 64) 16).setWidth 64),x.flags,x.ram⟩ Q
    rw [ip,addr,succ]
    exact cont

theorem headLow {n : Nat} {Q : View → Prop} {pc next : Addr} {d : BitVec 32}
    (site : Site pc (Form.read8 0 (.rip d)))
    (addr : pc + 7 + d.signExtend 64 = 0x62a9e8#64) (succ : pc + 7 = next)
    (ip : x.pc = pc)
    (cont : Cert n ⟨next,Vector.set x.regs 0 ((memLoad x.ram 0x62a9e8#64 8).setWidth 64),
      x.flags,x.ram⟩ Q) : Cert (n+1) x Q := by
  refine .issue site ip ?_ fun _ => ?_
  · change Inside Inputs (x.pc+7+d.signExtend 64) 1
    rw [ip,addr]
    exact headReadable 1 (by decide)
  · change Cert n ⟨x.pc+7,Vector.set x.regs 0
      ((memLoad x.ram (x.pc+7+d.signExtend 64) 8).setWidth 64),x.flags,x.ram⟩ Q
    rw [ip,addr,succ]
    exact cont

theorem lowIndex (h : Nat) :
    ((BitVec.ofNat 16 h).setWidth 64).setWidth 8 = BitVec.ofNat 8 h := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  omega

theorem toCount (h : Nat) :
    ((BitVec.ofNat 16 h).setWidth 64).setWidth 32 = RunService.counter h := by
  apply BitVec.eq_of_toNat_eq
  simp only [RunService.counter,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  omega

structure ToPoll (h : Nat) (x y : View) : Prop where
  pc : y.pc = 0x20970f
  eax : y.regs[0].setWidth 32 = RunService.counter h
  rcx : y.regs[1] = index h
  keep : KeepsRegs [0,1] x.regs y.regs
  mem : y.ram = x.ram

theorem toPoll (ip : x.pc = 0x209702)
    (head : memLoad x.ram 0x62a9e8#64 16 = BitVec.ofNat 16 h) :
    Cert 3 x (ToPoll h x) := by
  refine headWord (next := 0x209709) ip209702 (by decide +kernel) rfl ip ?_
  rw [head]
  slot_step ip209709 with [Direct.PrepCert.Form.extendByte,Direct.PrepParams.byteWrite,
    mergeGPR_32,lowIndex]
  slot_step ip20970c with [Direct.PrepPci.shl32,lowIndex]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · simp only [Vector.getElem_set,↓reduceIte]
    exact toCount h
  · simp only [Vector.getElem_set,↓reduceIte]
    rfl
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]

structure ToFields (h : Nat) (x y : View) : Prop where
  pc : y.pc = 0x209744
  rax : y.regs[0] = (BitVec.ofNat 8 h).setWidth 64
  rcx : y.regs[1] = index h
  r13 : y.regs[13] = 0x1605000
  keep : KeepsRegs [0,1,13] x.regs y.regs
  mem : y.ram = x.ram

theorem toFields (ip : x.pc = 0x209732)
    (head : memLoad x.ram 0x62a9e8#64 8 = BitVec.ofNat 8 h) :
    Cert 4 x (ToFields h x) := by
  apply Cert.atPc ip
  slot_step ip209732 with []
  refine headLow (next := 0x20973f) ip209738 (by decide +kernel) rfl rfl ?_
  rw [head]
  slot_step ip20973f with []
  slot_step ip209741 with [Direct.PrepPci.shl32]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,rfl⟩
  · simp
  · simp only [Vector.getElem_set,↓reduceIte]
    rfl
  · simp
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2.1,Ne.symm keep.2.2]

end Kernel.Proofs.Direct.SlotModel.NetRun.Rx
