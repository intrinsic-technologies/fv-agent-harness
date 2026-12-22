import Kernel.Proofs.PipeRetryLift
import Kernel.Proofs.PipeRetryTicks

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PipeRetry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open ProcessPipeCall SlotModel SlotModel.SysTransition
open SlotModel.Schedule (roundSlot)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem liftPlan (keep : ParkRetention) : LiftPlan := by
  intro w e sig b u ret idle first n flag d x t a wr m P Q h
  dsimp only
  intro number path raw output
  have rich := parkPlan (wr := wr) keep h path raw
  refine rich.history.weaken ?_
  rintro r c ⟨span,elapsed,done⟩
  have secure := span.map (Q := SlotModel.HighCert.TrapSecure (fun _ => False)
    (handlerStores w (roundSlot first n) wr) w e sig)
    fun _ _ _ _ _ hit => (raw _ _ _ _ hit.1).control.1
  have mx := RunGuardCold.mxcsrSpan span fun hit => (raw _ _ _ _ hit.1).check.1.1.2
  obtain ⟨res,kc⟩ := output r c done
  obtain ⟨out,fr⟩ := handlerReturn h number (span.map fun _ _ _ _ _ hit => hit.2)
    elapsed secure mx res kc
  exact ⟨out,fr,done⟩

end Kernel.Proofs.Direct.PipeRetry
