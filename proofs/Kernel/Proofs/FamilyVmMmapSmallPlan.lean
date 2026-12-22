import Kernel.Proofs.FamilyVmMmapHugeBack
import Kernel.Proofs.FamilyVmMmapSmallLoopJournal

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (entryAddr)
open Kernel.Proofs.Direct.UserAlloc (cursor4K cursor4K_nat)
open Kernel.Proofs.Direct.UserMap (MapCaller)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {model : PlatformState}
  {s : Fin 16} {u : View} {j stop k : Nat} {b : PlatformState}

theorem SmallHead.matches {z : View} {d : PlatformState} (h : SmallHead u j stop z)
    (mt : Matches z (view d)) : SmallHead u j stop (view d) :=
  ⟨by rw [mt.pc]; exact h.pc,by rw [mt.regs]; exact h.sp,by rw [mt.regs]; exact h.bp,
    by rw [mt.regs]; exact h.bx,by rw [mt.regs]; exact h.r13,by rw [mt.regs]; exact h.r14⟩

theorem pushTables (m : Ram) (v : Addr) : Frame BootPT.area m (memStore m 0x123feb8 v) :=
  (pushFrame m v).mono fun _ h hw => by unfold BootPT.area at h; unfold Window at hw; omega

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
