import Kernel.Proofs.PrepMsrKillInterval
import Kernel.Proofs.RunServiceManaged

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Kill
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.ProcessRun (releaseFixed)
open Kernel.Proofs.Direct.SlotModel.ProcessRun.Orphan (result result_fixed fixed)
open Kernel.Proofs.Direct.SlotModel.FaultDispatch (CleanupStep afterOwner)
open Kernel.Proofs.Direct.SlotModel.Schedule (owner)
open Kernel.Proofs.Direct.RunService (DriverWord Managed)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k j l head : Nat} {p i t : Fin 16} {orig a b c : PlatformState} {m : Ram}

namespace InactiveExit
variable (out : InactiveExit w e sig k a p i j b)
include out

theorem driver : Frame DriverWord a.cpu.external b.cpu.external := by
  obtain ⟨_,_,_,rel,clean⟩ := out.splitAt
  obtain ⟨_,run,mt⟩ := rel.release
  refine Frame.trans ?_ (clean.clean.driver stack)
  refine Frame.trans ((run.frame stack).mono ?_) (mt.mem.mono fun _ hp => hp.input)
  intro q hp
  have bounds := hp.range
  have low := stack.lo
  unfold releaseFixed FsRecovery.Close.OutsideTable Window
  refine ⟨?_,?_,?_,?_⟩ <;> omega

theorem scanOwner (mem : Frame Inputs (result b.cpu.external i 9) m) :
    owner m = afterOwner a.cpu.external i := by
  have read : Inside Inputs 0x20d1f8 4 := fpuOwner.mono fun _ hp => Workspace.input hp
  have ok : Inside (fixed i) 0x20d1f8 4 := by
    refine ⟨by decide,by decide,?_⟩
    intro q lo hi
    simp only [BitVec.reduceToNat] at hi
    unfold fixed Window
    exact ⟨fun _ => by omega,by omega⟩
  exact (mem.load (n := 32) read).trans
    (((result_fixed b.cpu.external i 9).load (n := 32) ok).trans out.fp)

theorem scanOwnerAt (mem : Frame Inputs (result b.cpu.external i 9) m)
    (old : owner a.cpu.external = t.val.toUInt32.toBitVec) :
    owner m = if t = i then 0xffffffff else t.val.toUInt32.toBitVec := by
  unfold owner at old
  rw [out.scanOwner mem, afterOwner, ProcessRun.ownsFp, old]
  by_cases hit : t = i
  · rw [ite_eq_left ((Direct.UserMap.index_test t i).mpr hit), ite_eq_left hit]
  · rw [ite_eq_right (mt (Direct.UserMap.index_test t i).mp hit), ite_eq_right hit]

theorem scanDriver (mem : Frame Inputs (result b.cpu.external i 9) m) :
    Frame DriverWord a.cpu.external m := by
  refine out.driver.trans (Frame.trans ((result_fixed _ i 9).mono ?_)
    (mem.mono fun _ hp => hp.input))
  intro q hp
  have := hp.range
  unfold fixed Window
  exact ⟨fun _ => by omega,by omega⟩

end InactiveExit

end Kernel.Proofs.Direct.SlotModel.Kill
