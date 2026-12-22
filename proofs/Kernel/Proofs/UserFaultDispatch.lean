import Kernel.Proofs.UserFaultSites
import Kernel.Proofs.Readback

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option pp.structureInstances false
set_option pp.maxSteps 380

variable {x y : View} {m : Ram} {i : Fin 16} {v : Addr}

def saved (x : View) : Ram :=
  memStore (memStore (memStore x.ram 0x123ff40 x.regs[5]) 0x123ff38 x.regs[3])
    0x123ff30 x.regs[0]

structure Base (m : Ram) (i : Fin 16) (y : View) : Prop where
  sp : y.regs[4] = 0x123ff30
  bp : y.regs[5] = 0x123ff40
  ax : y.regs[0] = BitVec.ofNat 64 i.val
  ram : y.ram = m

structure Started (m : Ram) (i : Fin 16) (v : Addr) (y : View) : Prop extends Base m i y where
  pc : y.pc = 0x200d16
  arg : y.regs[7] = 0x123ff50
  vector : memLoad y.ram 0x123ffc8 64 = v

structure Selected (m : Ram) (i : Fin 16) (v : Addr) (y : View) : Prop extends Base m i y where
  pc : y.pc = 0x200d29
  bx : y.regs[3] = 0x123ff50
  cx : y.regs[1] = v
  dx : y.regs[2] = v &&& 0xfffffffffffffffd
  si : y.regs[6] = 5

theorem current : ∀ i : Fin 16,
    condHolds 4 (cmpSpec (BitVec.ofNat 64 i.val) 0xffffffff) = false := by decide

theorem wide : ∀ i : Fin 16, (BitVec.ofNat 32 i.val).setWidth 64 = BitVec.ofNat 64 i.val := by
  decide

theorem saved_vector (x : View) :
    memLoad (saved x) 0x123ffc8 64 = memLoad x.ram 0x123ffc8 64 := by
  direct_readback [saved]

theorem start (pc : x.pc = 0x200d00) (sp : x.regs[4] = 0x123ff48)
    (arg : x.regs[7] = 0x123ff50) (slot : memLoad x.ram 0x20d1f0 32 = BitVec.ofNat 32 i.val)
    (num : memLoad x.ram 0x123ffc8 64 = v) : Cert 8 x (Started (saved x) i v) := by
  apply Cert.atPc pc
  slot_step ip200d00 with [sp]
  · slot_guard [sp]
  slot_step ip200d01 with [sp]
  slot_step ip200d04 with [sp]
  · slot_guard [sp]
  slot_step ip200d05 with [sp]
  · slot_guard [sp]
  slot_step ip200d06 with [sp]
  · slot_guard []
  slot_step ip200d0c with []
  slot_step ip200d11 with []
  refine Cert.jcc ip200d14 0x200d8b 0x200d16 (by decide +kernel) (by decide) (by decide) rfl ?_
  apply Cert.done
  have load := (congrArg (BitVec.setWidth 64) slot).trans (wide i)
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_⟩
  · simp
  · simp
  · simpa using load
  · rfl
  · change (if condHolds 4 (StatusFlags.ofRFLAGS
      ((cmpSpec ((memLoad x.ram 0x20d1f0 32).setWidth 64) 0xffffffff).store x.flags))
        then 0x200d8b else 0x200d16) = (0x200d16 : Addr)
    rw [StatusFlags.ofRFLAGS_store,load,current]
    rfl
  · simpa using arg
  · exact (saved_vector x).trans num

theorem mask_value (af : Bool) (a b : Addr) : (andSpec af a b).1 = a &&& b := rfl

theorem select (h : Started m i v y) : Cert 5 y (Selected m i v) := by
  have loaded : memLoad y.ram 0x123ffc8#64 64 = v := h.vector
  apply Cert.atPc h.pc
  slot_step ip200d16 with [h.arg]
  slot_step ip200d19 with [h.arg]
  · slot_guard [h.arg]
  slot_step ip200d1d with [h.arg,h.vector]
  slot_step ip200d20 with [Direct.FaultDispatch.maskVector,mask_value,h.vector]
  slot_step ip200d24 with [h.vector]
  apply Cert.done
  refine ⟨⟨?_,?_,?_,h.ram⟩,rfl,?_,?_,?_,?_⟩
  all_goals simp [h.sp,h.bp,h.ax,loaded]

theorem prologue (pc : x.pc = 0x200d00) (sp : x.regs[4] = 0x123ff48)
    (arg : x.regs[7] = 0x123ff50) (slot : memLoad x.ram 0x20d1f0 32 = BitVec.ofNat 32 i.val)
    (num : memLoad x.ram 0x123ffc8 64 = v) : Cert 13 x (Selected (saved x) i v) :=
  (start pc sp arg slot num).bind (m := 5) (fun _ h => select h)

structure Scheduled (x y : View) : Prop where
  pc : y.pc = 0x201f30
  sp : y.regs[4] = 0x123ff48
  arg : y.regs[7] = 0x123ff50
  ret : memLoad y.ram 0x123ff48 64 = 0x20749b
  ram : y.ram = x.ram

theorem schedule (pc : x.pc = 0x200d7d) (sp : x.regs[4] = 0x123ff30)
    (bx : x.regs[3] = 0x123ff50) (ret : memLoad x.ram 0x123ff48 64 = 0x20749b) :
    Cert 5 x (Scheduled x) := by
  apply Cert.atPc pc
  slot_step ip200d7d with [bx]
  slot_step ip200d80 with [sp]
  slot_step ip200d84 with [sp]
  · slot_guard []
  slot_step ip200d85 with [sp]
  · slot_guard []
  refine Cert.jump ip200d86 0x201f30 (by decide +kernel) (by decide) rfl ?_
  apply Cert.done
  exact ⟨rfl,by simp,by simp,ret,rfl⟩

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
