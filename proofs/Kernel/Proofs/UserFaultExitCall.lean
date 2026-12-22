import Kernel.Proofs.UserFaultDispatch
import Kernel.Proofs.ProcessRunGetpid
import Kernel.Proofs.ProcessRunExitStack

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun (entryAddr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option pp.structureInstances false
set_option pp.maxSteps 320

variable {m : Ram} {i : Fin 16} {status : Addr} {x y z : View}

structure Signaled (m : Ram) (i : Fin 16) (status : Addr) (y : View) : Prop extends Base m i y where
  pc : y.pc = 0x200d6a
  bx : y.regs[3] = 0x123ff50
  si : y.regs[6] = status

def called (m : Ram) : Ram := memStore m 0x123ff28 0x200d7d#64

structure Exiting (m : Ram) (i : Fin 16) (status : Addr) (y : View) : Prop where
  pc : y.pc = 0x200f70
  sp : y.regs[4] = 0x123ff28
  bp : y.regs[5] = 0x123ff40
  bx : y.regs[3] = 0x123ff50
  proc : y.regs[7] = entryAddr i
  si : y.regs[6] = status
  ram : y.ram = called m

theorem proc_addr : ∀ i : Fin 16,
    BitVec.ofNat 64 i.val * 0x390 + 0x20d210 = entryAddr i := by decide

theorem invoke (h : Signaled m i status x) : Cert 3 x (Exiting m i status) := by
  apply Cert.atPc h.pc
  slot_step ip200d6a with [h.ax]
  slot_step ip200d71 with []
  refine Cert.call ip200d78 0x200f70 0x200d7d (by decide +kernel) rfl (by decide) rfl ?_ ?_
  all_goals try direct_normalize
  · slot_guard [h.sp]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_⟩
  · simp [h.sp]
  · simpa using h.bp
  · simpa using h.bx
  · simpa using proc_addr i
  · simpa using h.si
  · simp [called,h.ram,h.sp]

theorem Exiting.fetch (h : Exiting m i status y) :
    memLoad y.ram 0x123ff28 64 = 0x200d7d := by
  rw [h.ram]
  exact read_back _ _ _ (by decide) (by decide)

theorem Exiting.ret (h : Exiting (saved x) i status y) (old : memLoad x.ram 0x123ff48 64 = 0x20749b) :
    memLoad y.ram 0x123ff48 64 = 0x20749b := by
  rw [h.ram]
  direct_readback [called,saved]
  exact old

theorem Exiting.frame (h : Exiting (saved x) i status y) :
    Frame (fun p => ¬ Window 0x123ff28 32 p) x.ram y.ram := by
  rw [h.ram]
  direct_frame [called,saved]

theorem Exiting.push (h : Exiting m i status y) :
    Cert 6 y (ProcessRun.ExitPushed y 0x123ff00 0x200d7d) :=
  ProcessRun.exit_push h.pc h.sp ⟨by decide,by decide⟩ h.fetch

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
