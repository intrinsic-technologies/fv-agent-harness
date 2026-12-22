import Kernel.Proofs.SlotModelMxcsr

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
  {b c : PlatformState} {o : StepObs}

theorem raiseVectorFp (s : Option AsyncSignal) (x : PlatformState) :
    VectorFpRegsEq (raiseSignal s x).cpu x.cpu := by
  rcases s with _ | (_ | _) <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem enterVectorFp (edge : Edge e sig i b c o)
    (h : let a := raiseSignal (sig i) b
         RunNmi.Prepared (bindAt e a) (input e a)) : VectorFpRegsEq c.cpu b.cpu := by
  rw [stepCpu edge (RunNmi.uniform_enter h).1]
  exact raiseVectorFp (sig i) b

variable [Kernel.Proofs.NetworkConfig]

theorem KernelInterruption.vectorFp (h : KernelInterruption w e sig i b c o) :
    VectorFpRegsEq c.cpu b.cpu := by
  cases h with
  | enter p => exact enterVectorFp p.trip.enter p.prepared
  | @leave k a d c o r p =>
    rw [p.returnCpu]
    exact raiseVectorFp (sig (k+1)) b

theorem Trap.Interruption.vectorFp (h : Trap.Interruption w e sig i b c o) :
    VectorFpRegsEq c.cpu b.cpu := by
  cases h with
  | enter p => exact enterVectorFp p.trip.enter p.prepared
  | @leave z k a d c o r p =>
    rw [p.leave.cpu]
    cases z <;> exact raiseVectorFp (sig (k+1)) b

end Kernel.Proofs.Direct.SlotModel
