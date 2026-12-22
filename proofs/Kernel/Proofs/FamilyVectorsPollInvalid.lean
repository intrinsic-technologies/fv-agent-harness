import Kernel.Proofs.BorrowFormsPollDispatch
import Kernel.Proofs.SlotModelHistoryPid

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {i : Fin 16} {x y : View} {ret : Addr} {s : TraceStates} {j : Nat} {ip : Addr}

theorem poll_handler (call : Caller i ret x) (h : Args x y) (pc : y.pc = 0x208488)
    (nr : number x = 30) : Cert 2 y (Handler x 30 ret) := by
  refine (tail208488 pc (h.stack call)).weaken ?_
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
    intro nr19
    exact absurd ((show number x = 19 from nr19).symm.trans nr) (by decide)
  · rw [sp,mem,h.mem,call.returnWord]

theorem poll_dispatch (call : Caller i ret x) (nr : number x = 30) :
    Cert 21 x (Handler x 30 ret) := by
  have path : Route 0x2082af 0x208488 (number x) 10 := nr.symm ▸ routePoll
  apply (select call (by rw [nr]; decide) path).bind (m := 2)
  intro y h
  exact poll_handler call h.toArgs h.pc nr

theorem poll_size (pc : x.pc = 0x208680) : Cert 3 x (Borrow.Poll.Sized x) := by
  apply Cert.atPc pc
  slot_step Borrow.Poll.ip208680 with []
  slot_step Borrow.Poll.ip208687 with []
  refine Cert.jcc32 Borrow.Poll.ip20868b 0x2088c5 0x208691 (by decide +kernel) rfl (by decide) rfl
    (.done ⟨?_,?_,?_,rfl⟩)
  · simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.cmp_ja,decide_eq_true_eq]
    rfl
  · rw [Vector.getElem_set_self]
    rfl
  · intro j hj k
    simp at k
    simp [Ne.symm k]

namespace Safe
dispatch_check poll_handler
dispatch_check poll_dispatch
dispatch_check poll_size
end Safe

namespace History
open Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Statement Kernel.Proofs.Checked.Execution
slot_history Safe.routePoll
slot_history Safe.tail208488
slot_history Safe.poll_handler
slot_history Safe.poll_dispatch
slot_history Safe.poll_size

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b a : PlatformState} {k : Nat}

end History

end Kernel.Proofs.Direct.SlotModel.SysTransition
