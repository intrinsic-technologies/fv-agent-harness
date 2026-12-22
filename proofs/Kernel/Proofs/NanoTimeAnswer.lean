import Kernel.Proofs.NanoTimeComplete
import Kernel.Proofs.SysTransitionTrace

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.Schedule (procTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {s : TraceStates}
variable {model b c : PlatformState} {u : Fin 16} {ip : Addr} {x y z : View}
variable {i j k q : Nat}

theorem Stored.answerAt (h : Stored s j u ip z y) (o : SysTransition.Origin s j u ip x) :
    SysTransition.AnswerAt s j u x (memLoad y.ram (procTF u + 112) 64) y := by
  rw [h.rax.read]
  refine ⟨h.schedule,?_,h.guards⟩
  intro d hd
  rw [o.regs]
  exact h.words d hd

theorem Scheduled.atSchedule (h : Scheduled w e sig model i j k u ip b q c)
    (o : SysTransition.Origin (traceWith e sig model) j u ip (view b)) :
    SysTransition.AnswerAt (traceWith e sig model) j u (view b)
      (memLoad c.cpu.external (procTF u + 112) 64) (view c) := by
  obtain ⟨_,_,_,_,out⟩ := h.answer
  exact out.answerAt o

theorem Scheduled.canResume (h : Scheduled w e sig model i j k u ip b q c)
    (o : SysTransition.Origin (traceWith e sig model) j u ip (view b)) :
    SysTransition.CanResume u c.cpu.external ↔ ip.toNat < 2^47 := by
  have ok := (h.atSchedule o).words.valid
  rw [o.regs,(Direct.SysTransition.saved_arguments _ ip).2.1] at ok
  exact ok

end Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
