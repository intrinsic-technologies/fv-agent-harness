import Kernel.Proofs.TrapLandingPair
import Kernel.Proofs.TrapLandingReturn
import Kernel.Proofs.SlotModelTrapPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
variable {a b c : PlatformState} {o : StepObs}

theorem Masked.interrupted (h : Masked b) (p : Trap.Interruption w e sig k a c o)
    (eq : a = normalized b) : BootPair.ModelReplay w e sig k b := by
  intro s source start model J u ctx
  cases p with
  | @enter z j x d y r t q =>
    subst eq
    exact h.enter q.prepared ctx
  | @leave z j x d y r t q =>
    subst eq
    cases z
    · exact h.leave (x := x.cpu) q.returning ctx
    · exact h.leaveNull (x := x.cpu) q.returning ctx

def UserStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  Checked e sig (Trap.Checked w e sig)

namespace UserStep
variable (h : UserStep w e sig k b c o)
include h

theorem live : Live.Tracked w e sig k b c o :=
  Checked.live (P := Trap.Checked w e sig) h (fun s => s.live)

theorem run : RunEdge w e sig k b c o := RunEdge.live h.live

theorem root : c.cpu.CR3 = b.cpu.CR3 := by
  rcases h with q | ⟨_,_,q⟩ <;> exact q.root

theorem priv : b.cpu.CPL = 0 ∧ c.cpu.CPL = 0 := by
  rcases h with q | ⟨_,_,q⟩ <;> exact q.priv

theorem replays : MacLog.Replays e (raiseSignal (sig k) b) :=
  Checked.replays (P := Trap.Checked w e sig) h (fun s => s.replays)

theorem modelReplay : BootPair.ModelReplay w e sig k b := by
  intro u source start model J x ctx
  rcases h with q | ⟨m,_,q⟩
  · exact q.modelReplay ctx
  rcases q with p | ⟨_,s⟩
  · exact m.interrupted p rfl ctx
  · exact m.ordinary s ctx

end UserStep

namespace Debug
def Step (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun j x y r => Trap.Checked w e sig j x y r ∨
    ∃ sp fl, Resumed w e (raiseSignal (sig j) x) sp fl y r

namespace Step
variable (h : Step w e sig k b c o)
include h

theorem live : Live.Tracked w e sig k b c o :=
  h.elim Trap.Checked.live fun ⟨_,_,s⟩ => s.tracked

theorem run : RunEdge w e sig k b c o := RunEdge.live h.live

theorem root : c.cpu.CR3 = b.cpu.CR3 :=
  h.elim Trap.Checked.root fun ⟨_,_,s⟩ => ((Kept.raise b _).trans s.kept).root

theorem priv : b.cpu.CPL = 0 ∧ c.cpu.CPL = 0 := by
  rcases h with q | ⟨_,_,s⟩
  · exact q.priv
  have eq := (raised_fields (sig k) b).2.2.2.2.2.2.1
  exact ⟨eq.symm.trans s.before.core.priv,s.ready.core.priv⟩

theorem replays : MacLog.Replays e (raiseSignal (sig k) b) :=
  h.elim Trap.Checked.replays fun ⟨_,_,s⟩ => s.iret.replays

theorem modelReplay : BootPair.ModelReplay w e sig k b := by
  intro u source start model J x ctx
  rcases h with q | ⟨sp,fl,s⟩
  · exact q.modelReplay ctx
  exact Returning.modelReplay (sp := sp) (fl := maskedFlags fl) s.iret ctx

end Step
end Debug

end Kernel.Proofs.Direct.SlotModel.TrapLanding
