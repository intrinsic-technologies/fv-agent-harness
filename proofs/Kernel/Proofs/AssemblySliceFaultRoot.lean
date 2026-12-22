import Kernel.Proofs.UserFaultAfterScanDevice
import Kernel.Proofs.ScheduleRunIdleTry
import Kernel.Proofs.PrepMapRead
import Kernel.Proofs.SysTransitionRetryReturn
import Kernel.Proofs.AssemblySliceCost

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.UserFault (Hardware)
open Kernel.Proofs.Direct.SlotModel.Schedule (RoundEntry IdleOutside OutsideScan scan_current)
open Kernel.Proofs.Direct.SlotModel.SysTransition (RestoreRoot rootAddr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000

namespace SysTransition
variable {m r : Ram} {slot : Option (Fin 16)}

theorem rootAddr.idle (slot : Option (Fin 16)) : Inside IdleOutside (rootAddr slot) 8 := by
  have h := rootAddr.input slot
  have small : (rootAddr slot).toNat + 8 ≤ 0x629300 := by
    cases slot with
    | none => decide
    | some i =>
      unfold rootAddr
      rw [Direct.ProcessRun.field_nat i (by decide)]
      omega
  refine ⟨h.1,h.2.1,fun p lo hi => ⟨h.2.2 p lo hi,?_⟩⟩
  unfold Window
  omega

theorem RestoreRoot.idle (h : RestoreRoot m slot) (fr : Frame IdleOutside m r) :
    RestoreRoot r slot := by
  have cur : Inside IdleOutside 0x20d1f0 4 := by
    refine ⟨scan_current.1,scan_current.2.1,fun p lo hi => ⟨(scan_current.2.2 p lo hi).1,?_⟩⟩
    simp only [BitVec.reduceToNat] at lo hi
    unfold Window
    omega
  refine ⟨(fr.load (n := 32) cur).trans h.cur,
    (fr.load (n := 64) (rootAddr.idle slot)).trans h.word,?_⟩
  cases slot with
  | none => exact True.intro
  | some i =>
    refine SlotSupervisor.Branch.frame h.tables (fr.mono ?_)
    intro p hp
    exact ⟨Inputs.tables hp,by unfold BootPT.area at hp; unfold Window; omega⟩

theorem RestoreRoot.scan (h : RestoreRoot m slot) (fr : Frame OutsideScan m r) :
    RestoreRoot r slot := by
  apply h.idle
  apply fr.mono
  rintro p ⟨inside,away⟩
  exact ⟨inside,by unfold Window at away ⊢; omega⟩

end SysTransition

namespace FaultDispatch
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {k l j n t : Nat} {x y c d u z : PlatformState} {i : Fin 16}
    {v : Int} {hv : Hardware v} {code : BitVec 32}

variable [Kernel.Proofs.NetworkConfig]

theorem AfterScan.rootWord (out : AfterScan w e sig i code j d n u t z) :
    memLoad z.cpu.external 0x20d010 64 = memLoad d.cpu.external 0x20d010 64 := by
  refine (out.recordsFrame.load (a := 0x20d010) (n := 64) ?_).trans
    ((ProcessRun.Orphan.result_fixed d.cpu.external i code).load ?_)
  · exact ⟨by decide,by decide,fun _ lo hi =>
      ⟨Nat.le_trans (by decide) lo,Nat.lt_of_lt_of_le hi (by decide)⟩⟩
  · refine ⟨by decide,by decide,?_⟩
    intro p lo hi
    simp only [BitVec.reduceToNat] at hi
    unfold ProcessRun.Orphan.fixed Window
    exact ⟨fun _ => by omega,by omega⟩

theorem AtOrphan.schedulerRoot (h : AtOrphan w e sig k x y i v hv l c j d)
    (out : AfterScan w e sig i (ProcessRun.exitStatus (view c)) j d n u t z) :
    RestoreRoot z.cpu.external Option.none := by
  obtain ⟨_,released,clean⟩ := h.out.cleanup
  have stack : ExitStack 0x123ff00 := ⟨by decide,by decide⟩
  have layout := clean.paging stack released.paging
  refine ⟨out.current.trans h.out.slot,out.rootWord.trans ?_,True.intro⟩
  rw [PrepMap.load64 _ (by decide)]
  exact layout.root.value

theorem AtScheduler.roundEntry (h : AtScheduler w e sig t u z) :
    RoundEntry 0x20749b (view z) := by
  obtain ⟨pc,sp,tf,outer⟩ := h.arguments
  exact ⟨pc,sp,tf,outer⟩

end FaultDispatch
end Kernel.Proofs.Direct.SlotModel
