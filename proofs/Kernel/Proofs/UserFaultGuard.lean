import Kernel.Proofs.UserFaultSignal
import Kernel.Proofs.LoaderBoundaryProtected
import Kernel.Proofs.SlotModelTrapCert

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch.Journal
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Direct.LoaderBoundary (AvoidCert Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false
set_option pp.maxSteps 320

variable {x y : View} {m : Ram} {i : Fin 16} {v s status : Addr}

def Keep (p : Addr) := SlotModel.LoaderBoundary.Protected p ∨ Trap.Ist p

abbrev Block := AvoidCert Keep SlotModel.Site

theorem stack {a : Addr} {n : Nat} {v : BitVec n}
    (mac : Separate a (n/8) 0x62a9c6 6) (flag : Separate a (n/8) 0x62a9d8 4)
    (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x1240000) :
    Avoids Keep (Write.store a v).journal := by
  have main := SlotModel.LoaderBoundary.protectedStore (v := v) mac flag (by omega) (by omega)
  have ist : Avoids Trap.Ist (Write.store a v).journal := by
    refine .store main.1 ?_ mac.1
    intro p hp here
    unfold Trap.Ist at here
    unfold Window at hp
    omega
  refine ⟨main.1,?_⟩
  rintro p b h (role | debug)
  · exact main.2 p b h role
  · exact ist.2 p b h debug

theorem start (pc : x.pc = 0x200d00) (sp : x.regs[4] = 0x123ff48)
    (arg : x.regs[7] = 0x123ff50) (slot : memLoad x.ram 0x20d1f0 32 = BitVec.ofNat 32 i.val)
    (num : memLoad x.ram 0x123ffc8 64 = v) : Block 8 x (Started (saved x) i v) := by
  apply AvoidCert.atPc pc
  slot_avoid_step ip200d00 with [sp]
  · slot_guard [sp]
  · exact stack (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  slot_avoid_step ip200d01 with [sp]
  slot_avoid_step ip200d04 with [sp]
  · slot_guard [sp]
  · exact stack (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  slot_avoid_step ip200d05 with [sp]
  · slot_guard [sp]
  · exact stack (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  slot_avoid_step ip200d06 with [sp]
  · slot_guard []
  slot_avoid_step ip200d0c with []
  slot_avoid_step ip200d11 with []
  refine AvoidCert.jcc ip200d14 0x200d8b 0x200d16 (by decide +kernel) (by decide) (by decide) rfl ?_
  apply AvoidCert.done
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

theorem select (h : Started m i v y) : Block 5 y (Selected m i v) := by
  have loaded : memLoad y.ram 0x123ffc8#64 64 = v := h.vector
  apply AvoidCert.atPc h.pc
  slot_avoid_step ip200d16 with [h.arg]
  slot_avoid_step ip200d19 with [h.arg]
  · slot_guard [h.arg]
  slot_avoid_step ip200d1d with [h.arg,h.vector]
  slot_avoid_step ip200d20 with [Direct.FaultDispatch.maskVector,mask_value,h.vector]
  slot_avoid_step ip200d24 with [h.vector]
  apply AvoidCert.done
  refine ⟨⟨?_,?_,?_,h.ram⟩,rfl,?_,?_,?_,?_⟩
  all_goals simp [h.sp,h.bp,h.ax,loaded]

theorem prologue (pc : x.pc = 0x200d00) (sp : x.regs[4] = 0x123ff48)
    (arg : x.regs[7] = 0x123ff50) (slot : memLoad x.ram 0x20d1f0 32 = BitVec.ofNat 32 i.val)
    (num : memLoad x.ram 0x123ffc8 64 = v) : Block 13 x (Selected (saved x) i v) :=
  (start pc sp arg slot num).bind (k := 5) (fun _ h => select h)

theorem schedule (pc : x.pc = 0x200d7d) (sp : x.regs[4] = 0x123ff30)
    (bx : x.regs[3] = 0x123ff50) (ret : memLoad x.ram 0x123ff48 64 = 0x20749b) :
    Block 5 x (Scheduled x) := by
  apply AvoidCert.atPc pc
  slot_avoid_step ip200d7d with [bx]
  slot_avoid_step ip200d80 with [sp]
  slot_avoid_step ip200d84 with [sp]
  · slot_guard []
  slot_avoid_step ip200d85 with [sp]
  · slot_guard []
  refine AvoidCert.jump ip200d86 0x201f30 (by decide +kernel) (by decide) rfl ?_
  apply AvoidCert.done
  exact ⟨rfl,by simp,by simp,ret,rfl⟩

theorem invoke (h : Signaled m i status x) : Block 3 x (Exiting m i status) := by
  apply AvoidCert.atPc h.pc
  slot_avoid_step ip200d6a with [h.ax,Direct.Form.mulImm32,Direct.Form.mul_value]
  slot_avoid_step ip200d71 with []
  refine AvoidCert.call ip200d78 0x200f70 0x200d7d (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [h.sp]
  · simp only [h.sp]
    exact stack (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_⟩
  · simp [h.sp]
  · simpa using h.bp
  · simpa using h.bx
  · simpa using proc_addr i
  · simpa using h.si
  · simp [called,h.ram,h.sp]

end Kernel.Proofs.Direct.SlotModel.FaultDispatch.Journal
