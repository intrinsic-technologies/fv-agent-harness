import Kernel.Proofs.PrepMsrKillStack
import Kernel.Proofs.SlotModelHistorySchedule

namespace Kernel.Proofs.Direct.SlotModel.Kill
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {p : Fin 16} {s : TraceStates} {j k : Nat} {x y u z : View}
  {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {a : PlatformState}

theorem reply (args : OrdinaryAt s j p x y)
    (out : Kernel.Proofs.Direct.UserCopy.Returned 0x123fee8 0x200cae y u z) : Reply p z :=
  ⟨out.pc,out.sp,out.bx.trans args.bx,out.r15.trans args.stride⟩

theorem replyProof (args : OrdinaryAt s j p x y)
    (saved : Kill.Saved p x y u.ram) (ready : stateWord u.ram p = 1) (ax : u.regs[0] = 0)
    (out : Kernel.Proofs.Direct.UserCopy.Returned 0x123fee8 0x200cae y u z) :
    History.Safe.Proof 14 z (fun t => AtSchedule t ∧ AnswerWords p x 0 t.ram ∧
      CallFrame p z.ram t.ram) := by
  have ret : memLoad z.ram 0x123ff48 64 = 0x2070b2 := by rw [out.mem]; exact saved.ret.read
  have run : memLoad z.ram (stateCell p) 32 = 1 := by rw [out.mem,state_field]; exact ready
  have zero : z.regs[0] = 0 := (out.regs 0 (by decide) (by decide)).trans ax
  apply (History.Safe.Reply.nonblocking (reply args out) ret run (by rw [zero]; decide)).weaken
  rintro t ⟨sched,eq⟩
  rw [zero] at eq
  refine ⟨sched,?_,?_⟩
  · rw [eq,out.mem]
    exact answer_write saved.tf 0
  · rw [eq]
    have ra := rax_nat p
    unfold CallFrame
    refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
    intro q h lo hi
    apply h.1.1
    unfold Window
    rw [Direct.Schedule.procTF_nat]
    omega

end Kernel.Proofs.Direct.SlotModel.Kill
