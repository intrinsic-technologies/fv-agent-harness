import Kernel.Proofs.FamilyVmPhysRun
import Kernel.Proofs.RunGuardFreshTick

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept kept_roles kept_files)
set_option autoImplicit false
set_option maxRecDepth 8192

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}

abbrev PHist (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  Registry.PC.Avoid.OtherStep (Widen HistKept) w e sig

theorem histVm {model : PlatformState} {k : Nat} {a c : PlatformState} {o : StepObs}
    (h : PHist w e sig k a c o) : VmLog w e sig model k a c o :=
  VmLog.ofLogged ⟨h.1.1.kernel,h.1.1.safe,h.1.1.frame.mono fun p r => .inl (kept_roles p r),
    h.1.1.frame.mono fun p f => .inl (kept_files p f),h.1.1.mxcsr,h.1.1.control⟩ h.1.2

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
