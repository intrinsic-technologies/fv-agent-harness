import Kernel.Proofs.SlotModelOrdinary

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y : View} {i : Fin 16} {s : TraceStates} {j : Nat} {ip : Addr}
  {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n : Nat}
  {a : PlatformState} {r : Addr}

namespace Safe

theorem Origin.fresh (o : SysTransition.Origin s j i ip x) : Proof 162 x (Fresh i x) :=
  LoaderBoundary.protectedOrigin o

dispatch_check Origin.denied
dispatch_check check_runnable
dispatch_check check_block
dispatch_check check_seek
dispatch_check unwind

omit [Kernel.Proofs.NetworkConfig] in
theorem result_store (h : Testing i x 0x200cd1 y) :
    Proof 2 y (Unwind (memStore x.ram (raxCell i) x.regs[0])) := by
  apply AvoidCert.atPc h.ip
  slot_protected_step ip200cd1 with [h.stride,rax_cell,h.value]
  · exact rax_inside i
  · rw [rax_field]
    exact LoaderBoundary.protectedFrameWord (k := 14) i (by decide) _
  refine AvoidCert.jump ip200cd8 0x200ce7 (by decide) (by decide) rfl ?_
  exact .done ⟨rfl,h.sp,h.bx,by simp [h.mem]⟩

dispatch_check Reply.nonblocking
dispatch_check Rejected.answer
dispatch_check Origin.deny_answer
dispatch_check Origin.unknown_answer

end Safe

end Kernel.Proofs.Direct.SlotModel.SysTransition
