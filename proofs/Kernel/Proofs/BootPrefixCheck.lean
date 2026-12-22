import Kernel.Proofs.NmiHandler

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootPair
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

inductive ReplayCheck (w : InitialWorld) (e : PlatformEnv) (a : PlatformState) : Prop
  | issue : ProofAt w e a → ReplayCheck w e a
  | enter : CpuBoundary w e a → Nmi.ContextAt e a → Resume.Pending a → ReplayCheck w e a
  | leave {prev : X86.State Ram} : Nmi.Paused e prev (input e a) → ReplayCheck w e a

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {i : Nat} {b d : PlatformState} {o : StepObs}

theorem ReplayCheck.handler (h : Boundary w e b) (ctx : Nmi.ContextAt e b)
    (ip : inText b.cpu.RIP) (go : Resume.Eligible sig i b) (edge : Edge e sig i b d o) :
    ReplayCheck w e (raiseSignal (sig i) b) ∧
    ReplayCheck w e (raiseSignal (sig (i+1)) d) := by
  have ready := h.raise (sig i)
  have raised := Nmi.Context.raise ctx (sig i)
  have text : inText (raiseSignal (sig i) b).cpu.RIP := by
    rw [(raised_fields (sig i) b).2.2.2.2.2.1]
    exact ip
  have svc := Nmi.entered ready raised go.1
  have eq := (PlatformStepResult.next.inj (edge.symm.trans svc.exactStep)).1
  refine ⟨.enter ready.toCpuBoundary raised go.1,?_⟩
  rw [eq]
  exact .leave ((Nmi.paused ready raised text svc).raise (sig (i+1)))

end Kernel.Proofs.Direct.BootPair
