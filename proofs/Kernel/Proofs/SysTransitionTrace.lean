import Kernel.Proofs.SysTransitionObserved
import Kernel.Proofs.SysTransitionAnswer
import Kernel.Proofs.UserRunIssue
import Kernel.Proofs.SlotModelHandlers

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.ProcessRun
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {s : TraceStates} {i : Fin 16} {k n j : Nat} {ip r : Addr}
  {x y : View}

structure IssuedAt (w : InitialWorld) (e : PlatformEnv) (s : TraceStates) (j : Nat)
    (i : Fin 16) (ip : Addr) : Prop where
  origin : Origin s j i ip (view (s (j+1)))
  landed : Entry.Landed w e i (s (j+1))
  off : (s (j+1)).cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0
  pending : Ready w e (s (j+1)) ∨ UserRun.SysDebug i (s (j+1))
  request : Transport.service lm s j →
    Transport.request lm pin s j (j+1) (regRax (s j).cpu).toNat

structure AnswerAt (s : TraceStates) (j : Nat) (i : Fin 16) (x : View) (r : Addr)
    (y : View) : Prop extends AtSchedule y where
  words : AnswerWords i x r y.ram
  guards : Frame GuardBytes (s j).cpu.external y.ram

theorem Answer.atSchedule (h : Answer i x r y) (o : Origin s j i ip x)
    {z : View} (mt : Matches y z) : AnswerAt s j i x r z := by
  refine ⟨⟨mt.pc.trans h.pc,by rw [mt.regs,h.sp],by rw [mt.regs,h.tf],?_⟩,
    h.words.transfer mt.mem,?_⟩
  · exact (mt.mem.load (by direct_bounds)).trans h.ret
  · exact o.guards.trans ((h.frame.mono fun _ hp => GuardBytes.outside hp i).trans
      (mt.mem.mono fun _ hp => hp.input))

end Kernel.Proofs.Direct.SlotModel.SysTransition
