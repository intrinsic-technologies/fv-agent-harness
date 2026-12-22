import Kernel.Proofs.PrepPciCompare
import Kernel.Proofs.PrepPciLatch

namespace Kernel.Proofs.Direct.PortCodec

open X86.Machine X86Proofs Kernel.Spec.GrubBoot PrepPci
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

structure CfgSetup (j : Nat) (x y : View) : Prop where
  ip : y.pc = 0x2074d9
  sp : y.sp = 0x123fea8
  eax : y.regs[0].setWidth 32 = (siblingAddr j).toBitVec
  dx : y.regs[2].setWidth 16 = 0xcf8
  ram : y.ram = memStore (memStore x.ram 0x123feb0 x.regs[5]) 0x123fea8 (0x20b6f9#64)
  keep : KeepsRegs [0,2,4,5,6,7] x.regs y.regs

structure CfgReturn (x y : View) : Prop where
  ip : y.pc = 0x2074ea
  sp : y.sp = 0x123feb8
  dx : y.regs[2].setWidth 16 = 0xcfc
  bp : y.regs[5] = memLoad x.ram 0x123feb0 64
  ram : y.ram = x.ram
  keep : KeepsRegs [2,4,5,7] x.regs y.regs

def beforeCall (r : Regs) : Regs :=
  let r := r.set 4 0x123feb0
  let r := r.set 5 r[4]
  let r := r.set 7 (((r[7].setWidth 32) <<< 8).setWidth 64)
  let r := r.set 6 ((r[6].setWidth 32 ||| r[7].setWidth 32).setWidth 64)
  let r := r.set 6 ((r[6].setWidth 32 ||| 0x80000000).setWidth 64)
  r.set 7 0xcf8

theorem beforeCall_sp (r : Regs) : (beforeCall r)[4] = 0x123feb0 := by
  simp [beforeCall]

def outRegs (r : Regs) : Regs :=
  let r := (beforeCall r).set 4 0x123fea8
  let r := r.set 0 ((r[6].setWidth 32).setWidth 64)
  r.set 2 ((r[7].setWidth 32).setWidth 64)

def inRegs (r : Regs) (saved : Addr) : Regs :=
  let r := (r.set 4 0x123feb0).set 7 0xcfc
  let r := (r.set 4 0x123feb8).set 5 saved
  r.set 2 ((r[7].setWidth 32).setWidth 64)

theorem setup_result {x : View} {j : Nat} (di : x.regs[7] = bump (endpoint + j*8))
    (si : x.regs[6] = 0) (f : Addr) :
    CfgSetup j x ⟨0x2074d9,outRegs x.regs,f,
      memStore (memStore x.ram 0x123feb0 x.regs[5]) 0x123fea8 (0x20b6f9#64)⟩ := by
  refine ⟨rfl,?_,?_,?_,rfl,?_⟩
  · change (outRegs x.regs)[4] = _
    simp [outRegs]
  · change (outRegs x.regs)[0].setWidth 32 = _
    simp (disch := decide) only [outRegs,beforeCall,Vector.getElem_set_self,Vector.getElem_set_ne,
      low_eax,di,si,bump,BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64)]
    change (0#32 ||| (BitVec.ofNat 32 (endpoint + j*8) <<< 8) ||| 0x80000000) = _
    rw [BitVec.zero_or,sibling_latch]
  · change (outRegs x.regs)[2].setWidth 16 = _
    simp [outRegs,beforeCall]
  · intro i hi keep
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at keep
    simp (disch := omega) only [outRegs,beforeCall,Vector.getElem_set_ne]

theorem return_result (x : View) :
    CfgReturn x ⟨0x2074ea,inRegs x.regs (memLoad x.ram 0x123feb0 64),x.flags,x.ram⟩ := by
  refine ⟨rfl,?_,?_,?_,rfl,?_⟩
  · change (inRegs _ _)[4] = _
    simp [inRegs]
  · simp [inRegs]
  · simp [inRegs]
  · intro i hi keep
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at keep
    simp (disch := omega) only [inRegs,Vector.getElem_set_ne]

end Kernel.Proofs.Direct.PortCodec
