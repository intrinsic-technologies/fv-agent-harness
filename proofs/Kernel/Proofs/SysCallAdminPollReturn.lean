import Kernel.Proofs.SysCallAdminReturn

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
  {b c y : PlatformState} {z : View} {h : Nat} {r : Addr}

theorem loopInside {a : Addr} (lo : 0x123fe00 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x123fed0) :
    Inside (fun p => Inputs p ∧ ¬ Window 0x123fde8 24 p) a 8 :=
  ⟨by omega,by omega,fun p l u => ⟨(inputArea (n := 8) lo hi).2.2 p l u,
    fun w => by unfold Window at w; omega⟩⟩

variable [Kernel.Proofs.NetworkConfig]

theorem Returned.rebase (out : Returned w e r (view y) c)
    (fr : Frame (fun p => Inputs p ∧ ¬ Window 0x123fde8 24 p) z.ram y.cpu.external) :
    Returned w e r z c := by
  have sv (a : Addr) (lo : 0x123fe00 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x123fed0) :
      memLoad (view y).ram a 64 = memLoad z.ram a 64 := fr.load (loopInside lo hi)
  refine ⟨out.ready,out.state,out.ip,out.sp,by rw [out.bx,sv _ (by decide) (by decide)],
    by rw [out.r12,sv _ (by decide) (by decide)],by rw [out.r13,sv _ (by decide) (by decide)],
    by rw [out.r14,sv _ (by decide) (by decide)],by rw [out.r15,sv _ (by decide) (by decide)],
    by rw [out.bp,sv _ (by decide) (by decide)],?_⟩
  exact (fr.mono fun p hp => ⟨hp.1,fun w => hp.2 (by unfold PollArea Window at *; omega)⟩).trans
    out.frame

end Kernel.Proofs.Direct.SlotModel.NetRun.Admin
