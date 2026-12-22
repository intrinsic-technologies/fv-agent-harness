import Kernel.Proofs.ScheduleRunWaitingChoice
import Kernel.Proofs.ScheduleRunWaitingPass

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (CheckedTick PeerImage PeerStatus)
open SlotModel.Schedule (stateWord LoadTarget LoadSite IdleChosen ScanReturn IdleOutside
  OutsideScan AtCall call_scan_frame load_site scan_outer)
open SlotModel.SysTransition (slotNum slotWord)
open SlotModel.FaultDispatch (Context dispatchCheckedTick idle_scan boot_outside)
open ProcessRun (field field_load fieldAddr lm)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {k cost : Nat} {u : Option (Fin 16)} {ret : Addr} {v : Fin 16}

theorem WaitingScan.runnablePeer (h : WaitingScan w e sig b k x u ret)
    (run : stateWord x.cpu.external v = 1) :
    PeerImage x.cpu.external v ∧ PeerStatus x.cpu.external v := by
  have live : field x v lm.procStateOff = 1 :=
    UInt32.toBitVec_inj.mp ((field_load x v (off := 688) (by decide)).symm.trans run)
  exact h.peers v (.inl live)

theorem WaitingScan.loadTarget (h : WaitingScan w e sig b k x none ret)
    (run : stateWord x.cpu.external v = 1) :
    LoadTarget v (memLoad x.cpu.external (fieldAddr v 736) 64) x.cpu.external := by
  have img := (h.runnablePeer run).1
  refine ⟨img.fx,Schedule.installed_of_image h.image _,?_,img.root,rfl,img.fsLow⟩
  rw [h.root.cur]
  exact (by decide +kernel : ∀ i : Fin 16, slotWord none ≠ (slotNum i).setWidth 32) v

def WaitingLoadAt (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (ret : Addr) (v : Fin 16) (cost k : Nat) (x : PlatformState) : Resume.Post :=
  fun l y =>
    WaitingAdvance w e sig b none ret cost k x l y ∧
    Context w e y ∧ LoadSite v y ∧ memLoad y.cpu.external 0x123ff48 64 = ret ∧
    stateWord y.cpu.external v = 1 ∧ PeerStatus y.cpu.external v ∧
    LoadTarget v (memLoad y.cpu.external (fieldAddr v 736) 64) y.cpu.external

end Kernel.Proofs.Direct.RunGuardCold
