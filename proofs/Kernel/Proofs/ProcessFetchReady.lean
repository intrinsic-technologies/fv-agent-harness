import Kernel.Proofs.ProcessBoundary
import Kernel.Proofs.UserInstrOpcode
import X86Proofs.Step.ReadyToStep

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessBoundary

open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {k : Nat} {i : Fin 16}

theorem steppedReady (boot : Booted pin w e b) (cov : CoveredPrefix e sig b k)
    (user : ProcessView.User (traceWith e sig b) k i) :
    UserRun.Ready i (steppedWith e sig b k) :=
  (ready boot cov user).raise (sig k)

structure UserControls (e : PlatformEnv) (x : PlatformState) : Prop where
  machine : Walk.Machine (bindAt e x) (input e x)
  cpu : CpuReady (input e x)
  features : letI : Bindings := bindAt e x
             DecoderFeatures (input e x)
  cr0 : Prelude.SupportedIntegerCR0 x.cpu.CR0
  cr4 : Prelude.SupportedIntegerCR4 x.cpu.CR4
  pks : x.cpu.CR4.PKS = 0
  smrr : Prelude.SMRRUnblocked (bindAt e x) (input e x)

omit [Kernel.Proofs.NetworkConfig] in
theorem controls (h : UserRun.Ready i x) (he : EnvValid c6iMetalLayout e) :
    UserControls e x := by
  letI : Bindings := bindAt e x
  have m := h.slot.machine he
  have cr4 : Prelude.SupportedIntegerCR4 x.cpu.CR4 := by
    rw [h.slot.system.cr4]
    exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl⟩,⟨rfl⟩,⟨rfl⟩,⟨rfl⟩⟩
  refine ⟨m,⟨h.slot.user.flat,⟨m.lme,m.lma⟩,cr4.toVirtualInterruptsDisabled,
    ⟨h.slot.system.dr7⟩,h.aet⟩,UserInstr.features m.env _,Walk.supported m.cr0,
    cr4,?_,m.env.smrr _⟩
  rw [h.slot.system.cr4]
  rfl

end Kernel.Proofs.Direct.ProcessBoundary
