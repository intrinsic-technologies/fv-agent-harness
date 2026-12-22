import Kernel.Proofs.AssemblyLocalRow
import Kernel.Proofs.FamilyVmPhysTransfer

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit.Memory
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open SlotModel.SysTransition (IssuedCall SavedFrame)
open SlotModel.Schedule (stateWord)
open SlotModel.ProcessRun (fdBytes same_entry)
open RunGuardCold (ParkLocal ParkSlot)
open ProcessRun (RoleBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b y : PlatformState} {k l : Nat} {i : Fin 16}

theorem memoryLocal (entry : PhysicalEntry ServiceVisits w e sig b k i)
    (path : Span e sig (PhysicalTick VisitInvariant w e sig b) (k+1) (traceWith e sig b (k+1)) l y)
    (priv : y.cpu.CPL = 0) (run : stateWord y.cpu.external i = 1)
    (roles : Frame RoleBytes (traceWith e sig b k).cpu.external y.cpu.external)
    (saved0 : i ≠ 0 → Frame (SavedFrame 0) (traceWith e sig b k).cpu.external y.cpu.external)
    (fds : ∀ v, v ≠ i → Frame (fdBytes v) (traceWith e sig b k).cpu.external y.cpu.external)
    (driver : Frame RunService.DriverWord (traceWith e sig b k).cpu.external y.cpu.external)
    (filter : Frame (Window 0x62a9c0 22) (traceWith e sig b k).cpu.external y.cpu.external) :
    ParkLocal (traceWith e sig b) l y := by
  apply entry.localOf path priv ⟨filter,?_,?_⟩ (fun h => h.frame roles)
  · intro wait
    by_cases i0 : i = 0
    · subst i0
      have two : stateWord y.cpu.external 0 = 2 :=
        (ProcessRun.field_load y 0 (off := 688) (by decide)).trans (congrArg UInt32.toBitVec wait)
      exact ((by decide : (1 : BitVec 32) ≠ 2) (run.symm.trans two)).elim
    · exact parkSlot0 roles (saved0 i0)
  · have same := MacLog.flag_frame (m := (traceWith e sig b k).cpu.external) (r := y.cpu.external)
      (fun j => driver _ (.inr ⟨j,rfl⟩))
    exact fun up down => up (same.trans down)
  · intro before v dead d
    have ne : v ≠ i := by
      rintro rfl
      change stateWord y.cpu.external v = 0 ∨ stateWord y.cpu.external v = 3 at dead
      rw [run] at dead
      exact (by decide : ¬ ((1 : BitVec 32) = 0 ∨ (1 : BitVec 32) = 3)) dead
    rw [← FsRecovery.entry_number,same_entry (fds v ne) d,FsRecovery.entry_number]
    exact before v (by rw [← (SlotModel.Kill.role_words roles v).1]; exact dead) d

end Kernel.Proofs.Direct.NetRun.DenialVisit.Memory
