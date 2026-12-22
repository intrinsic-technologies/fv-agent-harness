import Kernel.Proofs.FamilyWait4FreshAnswer

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here)
open Assembly.Slice (LaterUser UserResources)
open SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j n : Nat} {i : Fin 16} {ip : Addr}

theorem waitBlockedDone {h : PlatformState} {z yv : View} {c : PlatformState}
    (hw : valid w)
    (word : memLoad (Direct.HighCert.mask w (view h)).ram 0x123ff18 64 = 0x200cae)
    (done : SlotModel.SysTransition.WaitDone 0x123ff18 (Direct.HighCert.mask w (view h)) i z)
    (shz : Direct.HighCert.Shadow w z yv) (regs : (view c).regs = yv.regs)
    (bl : (view c).regs[0] = KernelObjects.Dispatch.kBlock) : BodyDone w (view h) yv := by
  have ax : z.regs[0] = KernelObjects.Dispatch.kBlock := by
    rw [← shz.regs,← regs]
    exact bl
  rcases done with ⟨_,r⟩ | ⟨k,m,_,_,r,_⟩ | ⟨m,r,fm⟩
  · exact waitStrictDone hw word r
      (Direct.FamilyWait4.push_frame (.inl rfl) (Direct.HighCert.mask w (view h))) shz
  · have v := r.ax.symm.trans ax
    have lt := (Direct.FamilyWait4.pidAt m k).isLt
    have eq := congrArg BitVec.toNat v
    rw [BitVec.toNat_setWidth] at eq
    have kb : (KernelObjects.Dispatch.kBlock).toNat = 0x4000000000000000 := by decide
    omega
  · have v := r.ax.symm.trans ax
    exact absurd v (by decide)

end Kernel.Proofs.Direct.RunGuardCold.Fresh
