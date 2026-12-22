import Kernel.Proofs.NicExecStart
import Kernel.Proofs.ColdGuardSlotRules

namespace Kernel.Proofs.Direct.NicExec
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b₀ b c : PlatformState} {i j : Nat} {x : View} {r : Regs} {on : Bool}

theorem guardRestore (pc : x.pc = 0x208f12) (sp : x.regs[4] = 0x123fe90)
    (h : Saved r x.ram) : GuardCert 8 x (Restored r x) := by
  apply GuardCert.atPc pc
  guard_step ip208f12 with [sp]
  guard_step ip208f19 with [sp]
  · direct_guard []
  guard_step ip208f1a with [sp]
  · direct_guard []
  guard_step ip208f1c with [sp]
  · direct_guard []
  guard_step ip208f1e with [sp]
  · direct_guard []
  guard_step ip208f20 with [sp]
  · direct_guard []
  guard_step ip208f22 with [sp]
  · direct_guard []
  refine GuardCert.retTo ip208f23 0x208032 (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · direct_guard []
  · exact h.ret
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,rfl⟩
  all_goals try simp
  · exact h.bx
  · exact h.bp
  · exact h.r12
  · exact h.r13
  · exact h.r14
  · exact h.r15

theorem guardCallRoles (pc : x.pc = 0x208032) (sp : x.regs[4] = 0x123ffe0) :
    GuardCert 1 x (Called 0x208040 0x208037 0x123ffd8 x) :=
  guardedCall ip208032 pc (by decide +kernel) (by decide) (by decide)
    (by rw [sp]; decide) (by direct_guard []) (by decide)

theorem guardResumeRoles (pc : x.pc = 0x208f12) (sp : x.regs[4] = 0x123fe90)
    (h : Saved r x.ram) :
    GuardCert 9 x (fun z => ∃ y, Restored r x y ∧ Called 0x208040 0x208037 0x123ffd8 y z) :=
  (guardRestore pc sp h).bind (m := 1) fun y done =>
    (guardCallRoles done.pc done.sp).weaken fun _ entry => ⟨y,done,entry⟩

end Kernel.Proofs.Direct.NicExec
