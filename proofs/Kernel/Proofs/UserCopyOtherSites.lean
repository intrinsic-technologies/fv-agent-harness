import Kernel.Proofs.UserCopyOther
import Kernel.Proofs.UserCopySites

namespace Kernel.Proofs.Direct.CopyGuard
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Proofs.Checked.Execution
set_option autoImplicit false

variable {pc : Addr} {P : Addr → Prop} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {i : Fin 16} {k : Nat} {a b c : PlatformState} {o : StepObs}

theorem Away.noEntry (h : Away pc) : NoEntry pc := ⟨h.1,h.2.2⟩

theorem Away.site (h : Away a.cpu.RIP) : Site e sig k a i := .other h.noEntry

variable [Kernel.Proofs.NetworkConfig]

theorem OtherStep.withSite (s : OtherStep P w e sig k a c o) :
    WithSite e sig i (Registry.PC.Avoid.OtherStep P w e sig) k a c o :=
  ⟨s.original,s.2.2.1,s.2.site⟩

end Kernel.Proofs.Direct.CopyGuard
