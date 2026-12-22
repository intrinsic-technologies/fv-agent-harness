import Kernel.Proofs.FamilyVectorsPollSteps

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.Schedule (roundSlot retrySp)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtRetryHandler procWord ParkKeep WideKeep widen_kfree widen_klow)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b x a : PlatformState}
  {u : Option (Fin 16)} {ret : Addr} {idle flag : Bool} {first n k j : Nat}
  {t : Addr} {i : Fin 16} {xm z : View}

theorem invalidExit
    (hp : z.pc = 0x20858a ∧ z.regs[4] = t + 8 ∧ z.regs[0] = invalid ∧
      KeepsRegs [0,4] xm.regs z.regs ∧ z.ram = xm.ram) : PollExit i t 0x20858a xm z := by
  obtain ⟨pc,sp,ax,keep,ram⟩ := hp
  unfold PollExit
  exact ⟨invalid,⟨pc,sp,ax,keep 3 (by decide) (by decide),keep 5 (by decide) (by decide),
    keep 12 (by decide) (by decide),keep 13 (by decide) (by decide),
    keep 14 (by decide) (by decide),keep 15 (by decide) (by decide)⟩,by rw [ram]; exact Frame.refl _⟩

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
