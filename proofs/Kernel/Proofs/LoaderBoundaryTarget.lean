import Kernel.Proofs.LoaderBoundaryEntry
import Kernel.Proofs.LoaderBoundarySysCall
import Kernel.Proofs.LoaderBoundarySave
import Kernel.Proofs.LoaderBoundaryAdopted
import Kernel.Proofs.SysTransitionFresh
import Kernel.Proofs.SlotModelHandlers
import Kernel.Proofs.LoaderBoundarySlot

namespace Kernel.Proofs.Direct.SlotModel.LoaderBoundary
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Schedule
open SlotModel.SysTransition
open Direct.LoaderBoundary (LogCert controls_input PidBound Retained)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {i : Fin 16} {x y : View} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c model : PlatformState} {j k : Nat} {ip : Addr}

theorem logTarget (pc : x.pc = 0x207070)
    (cur : ramReadU32 x.ram KernelLinkMap.pinned.currentSlotAddr = i.val.toUInt32) :
    LogCert Site 162 x (Fresh i x) := by
  apply LogCert.bind (k := 135) (logEntry pc)
  intro y a
  have current : memLoad y.ram 0x20d1f0 32 = i.val.toUInt32.toBitVec := by
    refine (a.frame.load ?_).trans ?_
    · unfold Inside OutsideEntry Window
      simp only [BitVec.reduceToNat]
      exact ⟨by omega,by omega,fun _ _ _ => by omega⟩
    · rw [current_load,cur]
  apply LogCert.bind (k := 119) (logCallSave a.pc a.sp a.arg current)
  intro z b
  have ret : memLoad z.ram 0x123ff18 64 = 0x200ca6 := by
    rw [b.mem]
    exact word64_at _ _ _
  apply LogCert.bind (k := 3) (logSaveFrame b.pc b.sp b.src b.dst ret)
  intro u c
  exact (logCallTarget b c).weaken fun _ h => h.fresh a b c

variable [Kernel.Proofs.NetworkConfig]

theorem logOrigin {s : TraceStates} (o : Origin s j i ip x) : LogCert Site 162 x (Fresh i x) :=
  logTarget o.pc ((same_current o.guards).trans o.current)

end Kernel.Proofs.Direct.SlotModel.LoaderBoundary
