import Kernel.Proofs.BorrowFormsTail
import Kernel.Proofs.BorrowFormsHandoff

namespace Kernel.Proofs.Direct.Borrow
open X86 X86.Helpers X86.Machine X86Proofs NicExec
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x : View}

structure RegPost (x : View) (next : Addr) (changes : List Nat) (y : View) : Prop where
  pc : y.pc = next
  ram : y.ram = x.ram
  control : clearStatusFlags y.flags = clearStatusFlags x.flags
  keep : KeepsRegs changes x.regs y.regs

structure PageStart (x y : View) : Prop extends RegPost x 0x208bf1 [0,1] y where
  ax : y.regs[0] = 0
  cx : y.regs[1] = 512

theorem page_start (pc : x.pc = 0x208bea) : GuardCert 2 x (PageStart x) := by
  apply GuardCert.atPc pc
  guard_step ip208bea with []
  guard_step ip208bec with []
  apply GuardCert.done
  refine ⟨⟨rfl,rfl,clearStatusFlags_store _ _,?_⟩,by simp,by simp⟩
  intro j hj k
  simp at k
  simp [Ne.symm k.1,Ne.symm k.2]

structure PageBase (x y : View) : Prop extends RegPost x 0x208bfb [7] y where
  di : y.regs[7] = x.regs[7] - 4096

theorem page_base (pc : x.pc = 0x208bf4) : GuardCert 1 x (PageBase x) := by
  apply GuardCert.atPc pc
  guard_step ip208bf4 with [Form.subImm32,Form.sub_value]
  apply GuardCert.done
  refine ⟨⟨rfl,rfl,clearStatusFlags_store _ _,?_⟩,?_⟩
  · intro j hj k
    simp at k
    simp [Ne.symm k]
  · rw [Vector.getElem_set_self]
    rfl

structure MacStart (x y : View) : Prop extends RegPost x 0x208c11 [1,6] y where
  si : y.regs[6] = 0x62a9c6
  cx : y.regs[1] = 0

theorem guard_leaRip {n : Nat} {Q : View → Prop} {pc : Addr}
    {rex : UInt8} {r : BitVec 3} {d : BitVec 32} (site : Site pc (Form.lea rex r (.rip d)))
    (a next : Addr) (hd : pc+7+d.signExtend 64 = a) (hf : pc+7 = next) (ip : x.pc = pc)
    (cont : GuardCert n ⟨next,x.put (Form.operandReg rex r) a,x.flags,x.ram⟩ Q) :
    GuardCert (n+1) x Q := by
  refine .issue site ip trivial (fun _ => .nil) (fun _ => ?_)
  change GuardCert n ⟨x.pc+7,x.put (Form.operandReg rex r)
    ((x.pc+7+d.signExtend 64).setWidth 64),x.flags,x.ram⟩ Q
  rw [ip,hd,hf,BitVec.setWidth_eq]
  exact cont

theorem mac_start (pc : x.pc = 0x208c08) : GuardCert 2 x (MacStart x) := by
  refine guard_leaRip ip208c08 0x62a9c6 0x208c0f (by decide +kernel) rfl pc ?_
  guard_step ip208c0f with []
  apply GuardCert.done
  refine ⟨⟨rfl,rfl,clearStatusFlags_store _ _,?_⟩,?_,by simp⟩
  · intro j hj k
    simp at k
    simp [Ne.symm k.1,Ne.symm k.2]
  · rw [Vector.getElem_set_ne _ _ (by decide),Vector.getElem_set_self]
    rfl

structure MacByte (x y : View) : Prop extends RegPost x 0x208c16 [2] y where
  dl : y.regs[2].setWidth 8 = x.regs[2].setWidth 8 &&& x.regs[0].setWidth 8

theorem mac_byte (pc : x.pc = 0x208c14) : GuardCert 1 x (MacByte x) := by
  apply GuardCert.atPc pc
  guard_step ip208c14 with [andBytes,PrepParams.byteAlu]
  apply GuardCert.done
  refine ⟨⟨rfl,rfl,clearStatusFlags_store _ _,?_⟩,?_⟩
  · intro j hj k
    simp at k
    simp [Ne.symm k]
  · rw [Vector.getElem_set_self,PrepParams.low_byte]
    rfl

structure StageStart (x y : View) : Prop extends RegPost x 0x208c30 [0,1,7] y where
  di : y.regs[7] = 0x800000
  cx : y.regs[1] = 2048
  ax : y.regs[0] = 0

theorem stage_start (pc : x.pc = 0x208c24) : GuardCert 3 x (StageStart x) := by
  apply GuardCert.atPc pc
  guard_step ip208c24 with []
  guard_step ip208c29 with []
  guard_step ip208c2e with []
  apply GuardCert.done
  refine ⟨⟨rfl,rfl,clearStatusFlags_store _ _,?_⟩,by simp,by simp,by simp⟩
  intro j hj k
  simp at k
  obtain ⟨n0,n1,n7⟩ := k
  simp [Ne.symm n0,Ne.symm n1,Ne.symm n7]

end Kernel.Proofs.Direct.Borrow
