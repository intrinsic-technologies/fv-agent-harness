import Kernel.Proofs.ScheduleRunParkRestore
import Kernel.Proofs.ScheduleRunRetryResume

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.Schedule (roundSlot scanTop RetryFrame stateWord Rechecked retry_checked
  retryCheckCost retryWrite wakeRam retryIndex retryTailCost Tried switchRetry)
open SlotModel.FaultDispatch.PrepCleanup (RootRich)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x z a : PlatformState} {u : Option (Fin 16)} {ret : Addr}
  {k first n d : Nat} {idle : Bool}

theorem ParkFacts.recheck (h : ParkFacts w e sig b u ret false k z)
    (cursor : RetryFrame idle first n ret (view z))
    (pc : z.cpu.RIP = 0x2085c2) (sp : z.cpu.GPR[4] = scanTop idle) :
    Resume.PlanCost e sig (RootRich w e sig (some 0))
      (retryCheckCost z.cpu.external (roundSlot first n)) k z (fun l y =>
        ParkFacts w e sig b u ret false l y ∧ Frame Inputs z.cpu.external y.cpu.external ∧
        Rechecked idle first n ret
          (if retryWrite z.cpu.external (roundSlot first n) z.cpu.GPR[0] then
            0x2085e3 else 0x2085f0) (view y) ∧ y.cpu.GPR[0] = z.cpu.GPR[0]) := by
  let ip := if retryWrite z.cpu.external (roundSlot first n) z.cpu.GPR[0] then
    (0x2085e3 : Addr) else 0x2085f0
  apply h.journal (P := Inputs)
    (Q := fun v => Rechecked idle first n ret ip v ∧ v.regs[0] = z.cpu.GPR[0])
    (fun _ hp => hp.1) (fun _ hp => hp)
  · apply Registry.PC.Journal.Cert.weaken (retry_checked cursor pc sp)
    rintro y ⟨hit,ax,mem⟩
    exact ⟨⟨hit,ax⟩,by rw [mem]; exact .refl _⟩
  · rintro v t ⟨hit,ax⟩ mt
    exact ⟨hit.matched mt,by rw [mt.regs]; exact ax⟩

end Kernel.Proofs.Direct.RunGuardCold
