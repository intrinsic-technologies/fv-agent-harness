import Kernel.Proofs.FamilyVmMmapPageLoop
import Kernel.Proofs.FamilyVmMmapPagePlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (entryAddr)
open Kernel.Proofs.Direct.UserAlloc (cursor4K cursor4K_nat)
open Kernel.Proofs.Direct.UserMap (MapCaller count_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {model : PlatformState}
  {s : Fin 16} {u : View} {k : Nat} {b : PlatformState} {m n : Ram} {S E p : Nat}

omit [Kernel.Proofs.NetworkConfig] in
theorem PageInv.mapped {i : Nat} (g : PageInv s u m) (hw : valid w) (hi : i < 16384)
    (fr : Frame (fun p => Resume.StableByte w p ∧ Direct.UserMap.offMap s (cursor4K i) 0x123feb8 p) m n)
    (lay : Direct.UserMap.LayoutWords n) : PageInv s u n := by
  have sl := s.isLt
  have cn := count_nat s
  refine ⟨g.fix.mapped hw hi fr lay,g.saved.frame fr fun q h => ⟨Direct.Inputs.stable hw ?_,?_⟩⟩
  · unfold Window at h; exact stackInput (by omega) (by omega)
  · unfold Window at h
    exact smallOff hi (by omega) (by unfold Window; omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem PMapHead.matches {z : View} {d : PlatformState} (h : PMapHead S E p z)
    (mt : Matches z (view d)) : PMapHead S E p (view d) :=
  ⟨by rw [mt.pc]; exact h.pc,by rw [mt.regs]; exact h.sp,by rw [mt.regs]; exact h.bp,
    by rw [mt.regs]; exact h.page,by rw [mt.regs]; exact h.start,by rw [mt.regs]; exact h.stop,
    by rw [mt.regs]; exact h.low⟩

abbrev PageExit (S : Nat) (z : View) : Prop :=
  z.pc = 0x20ba75 ∧ z.regs[4] = 0x123fec0 ∧ z.regs[0] = cursor4K S

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
