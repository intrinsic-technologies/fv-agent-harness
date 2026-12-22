import Kernel.Proofs.SysCallAdminPollReturn

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Admin
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NanoTime (mhz)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b c : PlatformState} {y z : View} {h : Nat} {r : Addr}

theorem Returned.rebase2 (out : Returned w e r y c)
    (sv : ∀ a : Addr, 0x123fe18 ≤ a.toNat → a.toNat + 8 ≤ 0x123fe48 →
      memLoad y.ram a 64 = memLoad z.ram a 64)
    (fr : Frame (fun p => Inputs p ∧ ¬ PollArea p) z.ram y.ram) : Returned w e r z c :=
  ⟨out.ready,out.state,out.ip,out.sp,by rw [out.bx,sv _ (by decide) (by decide)],
    by rw [out.r12,sv _ (by decide) (by decide)],by rw [out.r13,sv _ (by decide) (by decide)],
    by rw [out.r14,sv _ (by decide) (by decide)],by rw [out.r15,sv _ (by decide) (by decide)],
    by rw [out.bp,sv _ (by decide) (by decide)],fr.trans out.frame⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem scratchFrame' (dst : Addr) (h : Nat) (m : Ram) :
    Frame (fun p => ¬ Window 0x123fe08 16 p)
      m (Direct.NicAdmin.Submit.scratch 0x123fe48 dst h m) := by
  unfold Direct.NicAdmin.Submit.scratch
  refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (.refl _) (by decide) ?_) (by decide) ?_
  · intro p hp lo hi
    exact hp ⟨by simp at lo; omega,by simp at hi; omega⟩
  · intro p hp lo hi
    exact hp ⟨by simp at lo; omega,by simp at hi; omega⟩

end Kernel.Proofs.Direct.SlotModel.NetRun.Admin
