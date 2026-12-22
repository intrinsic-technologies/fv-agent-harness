import Kernel.Proofs.SysTransitionHistoryRefusal
import Kernel.Proofs.SlotModelHistoryPid
import Kernel.Proofs.SlotModelDispatchAll
import Kernel.Proofs.RandomRunCaller
import Kernel.Proofs.SysTransitionFresh
import Kernel.Proofs.RandomRunUAccess

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Dispatch
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem callGetrandom {i : Fin 16} {x y : View} {ret : Addr} (call : Caller i ret x) (h : Args x y)
    (more : extra x y) (pc : y.pc = popSite 33) : Cert 2 y (Handler x 33 ret) := by
  refine (tail208438 pc (h.stack call)).weaken ?_
  rintro z ⟨dest,regs,mem,_⟩
  have same : KeepsRegs [0,1,2,6,8,9] x.regs z.regs := regs ▸ h.restored
  have sp := same 4 (by decide) (by decide)
  have stable (j : Nat) (hj : j < 32) (h45 : j ∉ [4,5]) : z.regs[j] = y.regs[j] := by
    rw [regs]
    exact popped_keep y j hj h45
  refine ⟨dest,?_,same,mem.trans h.mem,?_⟩
  · intro low
    refine ⟨same 7 (by decide) (by decide),(stable 6 (by decide) (by decide)).trans h.first,
      (stable 2 (by decide) (by decide)).trans h.second,
      (stable 1 (by decide) (by decide)).trans h.third,?_,sp,rfl⟩
    intro nr
    exact ⟨(stable 8 (by decide) (by decide)).trans (more nr).1,
      (stable 9 (by decide) (by decide)).trans (more nr).2⟩
  · rw [sp,mem,h.mem,call.returnWord]

end Kernel.Proofs.Direct.SlotModel.SysTransition

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.Safe
set_option autoImplicit false
dispatch_check callGetrandom
end Kernel.Proofs.Direct.SlotModel.SysTransition.Safe

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
set_option autoImplicit false
slot_history Safe.tail208438
slot_history Safe.routeClockGettime
slot_history Safe.routeGetrandom
slot_history Safe.callGetrandom
end Kernel.Proofs.Direct.SlotModel.SysTransition
