import Kernel.Proofs.AssemblyStrongTick
import Kernel.Proofs.FsSyscallAltered

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {a c : PlatformState} {o : StepObs} {P : Addr → Prop}

theorem StrongTick.ofKernel {b : PlatformState}
    (tick : CheckedTick w e sig b k a c o)
    (step : SlotModel.KernelChecked w e sig k a c o)
    (safe : NicExec.SafeJournal (storesAt e (raiseSignal (sig k) a))) :
    StrongTick w e sig b k a c o :=
  ⟨CheckedRest.ofQuiet (QuietTick.ofKernel tick step safe),
    RunIngress.PairedAll.any (RunIngress.PairedAny.kernel step)⟩

theorem StrongTick.history (h : SlotModel.SysTransition.History.Step w e sig k a c o)
    (b : PlatformState) : StrongTick w e sig b k a c o :=
  ⟨CheckedRest.ofQuiet ⟨(RunGuardCold.Altered.Step.ofHistory h).checked,
    h.request.beforeStore,h.request.kernel.live.quiet.2.2⟩,
    RunIngress.PairedAll.any (RunIngress.PairedAny.kernel h.request.kernel)⟩

theorem StrongTick.avoid (h : Registry.PC.Avoid.Step P w e sig k a c o)
    (roles : ∀ p, ProcessRun.RoleBytes p → P p) (b : PlatformState) :
    StrongTick w e sig b k a c o :=
  StrongTick.ofKernel (RunGuardCold.Altered.Step.ofAvoid h roles).checked h.1.kernel h.1.safe

end Kernel.Proofs.Direct.Assembly.Slice
