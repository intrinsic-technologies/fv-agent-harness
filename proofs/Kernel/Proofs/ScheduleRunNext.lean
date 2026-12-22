import Kernel.Proofs.ScheduleRunHeld
import Kernel.Proofs.ScheduleRunPick
import Kernel.Proofs.SlotModelPick

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat)
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {x y z : View} {i j : Fin 16} {pid : BitVec 32} {result : Addr}

def successor (i : Fin 16) : Fin 16 := ⟨(i.val+1)%16,Nat.mod_lt _ (by decide)⟩

theorem ScanReady.successor_index (h : ScanReady x y)
    (cur : current x.ram = (slotNum i).setWidth 32) : scanIndex y = slotNum (successor i) := by
  unfold current at cur
  rw [scanIndex,h.base,h.count,scanBase,cur]
  exact (by decide +kernel : ∀ u : Fin 16,
    (((((slotNum u).setWidth 32 + 1).setWidth 64 + 0).setWidth 32) &&& 15#32).setWidth 64 =
      slotNum (successor u)) i

theorem pick_runnable (pc : x.pc = 0x208510) (sp : x.regs[4] = 0x123ff18)
    (ret : memLoad x.ram 0x123ff18 64 = 0x201f43)
    (cur : current x.ram = (slotNum i).setWidth 32)
    (run : memLoad x.ram (fieldAddr (successor i) 688) 32 = 1) :
    Cert 30 x (Picked (successor i) x) := by
  apply Cert.bind (m := 18) (scan_start pc sp)
  intro y h
  have ok : memLoad y.ram (fieldAddr (successor i) 688) 32 = 1 := by
    rw [h.ram,scanStack_state,run]
  apply Cert.bind (m := 9) (found_runnable h.pc (h.successor_index cur) ok)
  intro z hz
  exact scan_unwind hz.pc (hz.sp.trans h.sp) hz.picked (hz.ram.trans h.ram) ret

theorem Picked.held (h : Picked j x y) (i : Fin 16) : Frame (HeldBytes i) x.ram y.ram := by
  rw [h.ram]
  refine (scanStack_frame x).mono ?_
  intro p hp
  have := hp.offStack
  unfold Window
  omega

theorem Parked.scan (h : Parked i pid result x.ram) (f : Picked j x y) :
    Parked i pid result y.ram :=
  h.held (f.held i)

structure NextSelection (i : Fin 16) (x y : View) : Prop where
  pc : y.pc = 0x201f43
  sp : y.regs[4] = 0x123ff20
  ax : y.regs[0] = slotNum (successor i)
  tf : y.regs[3] = stackTF
  ret : memLoad y.ram 0x123ff48 64 = 0x2070b2
  held : ∀ u, Frame (HeldBytes u) x.ram y.ram

end Kernel.Proofs.Direct.SlotModel.Schedule
