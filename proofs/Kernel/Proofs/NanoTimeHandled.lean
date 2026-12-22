import Kernel.Proofs.NanoTimeDebug
import Kernel.Proofs.HighCertRegistered
import Kernel.Proofs.NanoTimeAnswer
import Kernel.Proofs.NanoTimeSelected
import Kernel.Proofs.NanoTimeService
import Kernel.Proofs.RunServiceMarked

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.Schedule (procTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {model b c : PlatformState} {u : Fin 16} {ip : Addr}
variable {i j k q h : Nat} {P : Check} {R : Resume.Post} {o : StepObs}

structure Completed (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (model : PlatformState) (j k h : Nat) (u : Fin 16) (ip : Addr)
    (q : Nat) (c : PlatformState) : Prop where
  selected : SlotModel.Selected w e u c
  marked : RunService.Marked e sig model h q c
  data : Resources e sig model k c.cpu.external
  covered : CoveredPrefix e sig model q
  answer : SysTransition.AnswerAt (traceWith e sig model) j u
    (view (traceWith e sig model (j+1))) (memLoad c.cpu.external (procTF u + 112) 64) (view c)
  valid : SysTransition.CanResume u c.cpu.external ↔ ip.toNat < 2^47
  execution : ∃ i b, AtHandler w e sig model j k h u ip i b ∧
    Interval w e sig model i j k u b q c ∧ Scheduled w e sig model i j k u ip b q c

theorem AtHandler.finish (a : AtHandler w e sig model j k h u ip i b)
    (hb : Booted pin w e model) (s : Start w e sig model j k u ip)
    (path : Interval w e sig model i j k u b q c)
    (out : Scheduled w e sig model i j k u ip b q c) :
    Completed w e sig model j k h u ip q c := by
  have old := a.selected
  have sel : SlotModel.Selected w e u c :=
    ⟨out.ready.toReady,out.state,old.system.transfer out.kept.regs,out.image,
      out.kept.root.trans old.root,out.memory path old.ready.bar old.memory,
      by rw [out.data.debugctl]; exact old.off⟩
  have owner := a.marked.through hb a.covered path
    (fun hit => ⟨hit.kernel.priv.1,hit.live.quiet.2.2,clockDma hit,hit.registerStep⟩)
    out.counters (fun down => out.online.trans down)
  obtain ⟨_,_,_,_,stored⟩ := out.answer
  exact ⟨sel,owner,out.resources a.data.layout,(path.traced a.marked.actual a.covered).1,
    stored.answerAt s.call.origin,out.canResume a.origin,i,b,a,path,out⟩

end Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
