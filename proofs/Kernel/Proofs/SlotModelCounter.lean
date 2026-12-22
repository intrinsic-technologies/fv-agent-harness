import Kernel.Proofs.MacLogState
import Kernel.Proofs.RunServiceCounters
import Kernel.Proofs.SlotModelFresh

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Direct.Schedule Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j k h : Nat}
  {b a : PlatformState} {ip : Addr} {i : Fin 16} {m r : Ram} {x y z u : View}

def CallFrame (i : Fin 16) (m r : Ram) : Prop :=
  Frame (fun p => OutsideCall i p ∧ Inputs p) m r

theorem Fresh.callFrame (fresh : Fresh i x y) (mem : z.ram = pushed y) (mt : Matches z u) :
    CallFrame i x.ram u.ram := by
  have fr := mt.mem
  rw [mem] at fr
  intro p hp
  exact (fr p hp.2).trans (fresh.afterPush.frame p hp.1)

theorem CallFrame.counters (fr : CallFrame i m r) : Frame RunService.CounterBytes m r := by
  intro p hp
  refine fr p ⟨?_,RunService.counter_input hp⟩
  unfold OutsideCall OutsideTF Window
  rw [procTF_nat]
  unfold RunService.CounterBytes Window at hp
  omega

theorem CallFrame.flag (fr : CallFrame i m r) :
    ramReadU32 r MacLog.flag = ramReadU32 m MacLog.flag := by
  apply MacLog.flag_frame
  intro f
  have eq : (MacLog.flagAddr f).toNat = 0x62a9d8 + f.val := by
    change (BitVec.ofNat 64 0x62a9d8 + BitVec.ofNat 64 f.val).toNat = _
    rw [← BitVec.ofNat_add,addr_nat (by omega)]
  refine fr (MacLog.flagAddr f) ⟨?_,Workspace.input (.inl (by omega))⟩
  unfold OutsideCall OutsideTF Window
  rw [procTF_nat,eq]
  omega

end Kernel.Proofs.Direct.SlotModel.SysTransition
