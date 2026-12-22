import Kernel.Proofs.UserFaultAfterScan
import Kernel.Proofs.RunServiceRegistration
import Kernel.Proofs.UserFaultCleanupService
import Kernel.Proofs.UserFaultMarked

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.UserFault (Hardware)
open Kernel.Proofs.Direct.SlotModel.ProcessRun (exitStatus releaseFixed)
open Kernel.Proofs.Direct.RunService (DriverWord Managed Marked Registration QuietCpu)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k l j n m head : Nat}
  {base x y c d u z : PlatformState} {i t : Fin 16} {v : Int} {hv : Hardware v} {code : BitVec 32}

theorem AtOrphan.driver (h : AtOrphan w e sig k x y i v hv l c j d) :
    Frame DriverWord y.cpu.external d.cpu.external := by
  have ha : ExitStack 0x123ff00 := ⟨by decide,by decide⟩
  obtain ⟨_,r,clean⟩ := h.out.cleanup
  obtain ⟨_,run,mt⟩ := r.release
  refine h.entry.call.driver.trans (Frame.trans ?_ (clean.driver ha))
  refine Frame.trans ((run.frame ha).mono ?_) (mt.mem.mono fun _ hp => hp.input)
  intro p hp
  have := hp.range
  unfold releaseFixed FsRecovery.Close.OutsideTable Window
  simp only [BitVec.reduceToNat]
  refine ⟨?_,?_,?_,?_⟩ <;> omega

namespace AfterScan
variable (h : AfterScan w e sig i code j d n u m z)
include h

theorem driver : Frame DriverWord d.cpu.external z.cpu.external := by
  refine Frame.trans ((ProcessRun.Orphan.result_fixed d.cpu.external i code).mono ?_)
    ((h.mem.mono fun _ hp => hp.input).trans h.sched.driver)
  intro p hp
  have := hp.range
  unfold ProcessRun.Orphan.fixed Window
  exact ⟨fun _ => by omega,by omega⟩

theorem current : memLoad z.cpu.external 0x20d1f0 32 = memLoad d.cpu.external 0x20d1f0 32 := by
  refine (h.recordsFrame.load (a := 0x20d1f0) (n := 32) ?_).trans
    ((ProcessRun.Orphan.result_fixed d.cpu.external i code).load ?_)
  · exact ⟨by decide,by decide,fun _ lo hi =>
      ⟨Nat.le_trans (by decide) lo,Nat.lt_of_lt_of_le hi (by decide)⟩⟩
  · refine ⟨by decide,by decide,?_⟩
    intro p lo hi
    simp only [BitVec.reduceToNat] at hi
    unfold ProcessRun.Orphan.fixed Window
    exact ⟨fun _ => by omega,by omega⟩

end AfterScan

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
