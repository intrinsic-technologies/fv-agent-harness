import Kernel.Proofs.SysTransitionStart
import Kernel.Proofs.RunServiceMarked
import Kernel.Proofs.EgressRunRegisterTrap

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.Schedule (OutsideTF procTF_nat)
open Kernel.Proofs.Direct.ProcessRun (lm)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k j n l t : Nat} {b c d : PlatformState} {i : Fin 16} {ip r : Addr} {o : StepObs}

namespace DispatchStep
variable (h : DispatchStep w e sig k c d o)
include h

theorem quiet : o.mmioWrites = [] := by
  rcases h with (p | ⟨_,_,entry,pre,eq⟩) | step
  · exact p.step.live.quiet.2.2
  · have hw := entry.landing.1.world
    have none := UserRun.mmio_empty (e := e) hw pre.ready.events entry.retirement.writes
    rw [eq] at none
    exact none
  · exact step.live.quiet.2.2

theorem registers : EgressRun.RegisterStep e sig k c d o := by
  rcases h with (p | ⟨_,_,entry,pre,eq⟩) | step
  · exact .debug p.step
  · have reg := EgressRun.RegisterStep.user entry.landing.1.world pre.ready.events entry.retirement
    dsimp only at reg
    rw [eq] at reg
    exact reg
  · exact .kernel step

theorem descriptors : UserRun.TableFrame c d := by
  rcases h with (p | ⟨_,_,entry,_,eq⟩) | step
  · exact p.step.descriptors
  · have tf := entry.tables
    dsimp only at tf
    rw [eq] at tf
    exact tf
  · exact .kernel step
end DispatchStep

namespace Queued
variable (q : Queued w e (traceWith e sig b) j i r d)
include q

theorem afterCall (call : IssuedCall w e sig b j i n ip) :
    Frame (fun p => Inputs p ∧ OutsideCall i p)
      (traceWith e sig b (j+1)).cpu.external d.cpu.external :=
  fun p hp => (q.frame p hp).trans (call.call.frame p hp.1).symm

theorem counters (call : IssuedCall w e sig b j i n ip) :
    Frame RunService.CounterBytes (traceWith e sig b (j+1)).cpu.external d.cpu.external := by
  apply (q.afterCall call).mono
  intro p hp
  refine ⟨RunService.counter_input hp,?_⟩
  unfold OutsideCall OutsideTF Window
  rw [procTF_nat]
  unfold RunService.CounterBytes Window at hp
  omega

end Queued

end Kernel.Proofs.Direct.SlotModel.SysTransition
