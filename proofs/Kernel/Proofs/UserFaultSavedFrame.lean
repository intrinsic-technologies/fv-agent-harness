import Kernel.Proofs.ProcessRunCleanup
import Kernel.Proofs.SysTransitionAnswer

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.UserFault (Hardware)
open Kernel.Proofs.Direct.SlotModel.ProcessRun (releaseFixed exitStatus)
open Kernel.Proofs.Direct.RoleLoader (SavedRegion proc_nat)
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat procTF_inside)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AnswerWords)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k l j n m : Nat}
  {x y c d u z : PlatformState} {i t : Fin 16} {v : Int} {hv : Hardware v}
  {p a : Addr} {code : BitVec 32} {r s : Ram} {b : View}

theorem preserveAnswer (fr : Frame (SavedRegion t) r s) (h : AnswerWords t b a r) :
    AnswerWords t b a s := by
  have region : Inside (SavedRegion t) (procTF t) 176 := by
    refine ⟨(procTF_inside t).1,(procTF_inside t).2.1,?_⟩
    intro p lo hi
    rw [procTF_nat] at lo hi
    left
    unfold Window
    rw [proc_nat]
    omega
  intro f small
  exact (h f small).frame fr (region.sub (8*f) 8 (by omega)).byte

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
