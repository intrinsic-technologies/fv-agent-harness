import Kernel.Proofs.ProcessRunForkVisit
import Kernel.Proofs.ProcessRunChildVM
import Kernel.Proofs.ProcessRunForkOrigin

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall CallFrame OutsideCall trapWord raxCell)
open Direct.Schedule (procTF procTF_nat cell OutsideTF)
open Direct.UserImage (acceptable mapped)
open Direct.LoaderBoundary (PidBound)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j k n : Nat}
  {b a d : PlatformState} {p c : Fin 16} {ip : Addr} {m r z : Ram}

theorem fork_counter (fr : CallFrame p m r) :
    memLoad r 0x20d1f4 32 = memLoad m 0x20d1f4 32 := by
  apply (fork_call_globals fr).load
  exact ⟨by decide,by decide,fun _ lo hi =>
    ⟨Nat.le_trans (by decide) lo,Nat.lt_of_lt_of_le hi (by decide)⟩⟩

structure ForkBirth (x : PlatformState) (ip : Addr) (p c : Fin 16) (d : PlatformState) : Prop where
  source : InheritSource x.cpu.external p c
  fit : acceptable x.cpu.external p c
  runnable : field d c lm.procStateOff = 1
  role : Child d c
  parent : field d c 696 = field x p lm.procPidOff
  id : memLoad d.cpu.external (fieldAddr c 692) 32 = memLoad x.cpu.external 0x20d1f4 32
  result : memLoad d.cpu.external (raxCell p) 64 = (field d c lm.procPidOff).toBitVec.setWidth 64
  mode : memLoad d.cpu.external (Schedule.modeAddr c) 32 = 0
  valid : FxState.ValidSlot d.cpu.external c
  vm : ChildVM x.cpu.external p c d.cpu.external
  counter : PidBound d.cpu.external
  words : ∀ t, t < 22 → WordAt d.cpu.external (cell (procTF c) t)
    (if t = 14 then 0 else trapWord (Direct.SysTransition.savedRegs x.cpu ip) t)
  values : ∀ t va u, userMappedByte d.cpu.external va u t ↔
    userMappedByte x.cpu.external va u (if t = c then p else t)

end Kernel.Proofs.Direct.SlotModel.ProcessRun
