import Kernel.Proofs.UserStepBusFetch
import X86Proofs.Instructions.Mov.Triple
import Kernel.Proofs.ProcessBoundary

namespace Kernel.Proofs.Direct.UserStepBus
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open X86.UserProcess (CodeMap codeRange)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

irq_rule X86Proofs.mov_r64_imm32_step
irq_rule X86Proofs.afterStep_writeResult_rip

variable {live : JobChannel.Startup.Window.Present} {i : Fin 16}

theorem armed [inst : Bindings] {s : BusCpu} (cpu : CpuReady s) (q : IRQ.Quiet s)
    (feat : DecoderFeatures s) (h : Ready inst live i s) :
    letI := userFetchModel live i; IRQ.Armed s := by
  letI := userFetchModel live i
  exact ⟨cpu,q,feat,h⟩

variable {e : PlatformEnv} {b : PlatformState} {t : BusCpu}

theorem busStep_of_step
    (h : letI : Bindings := bindAt e b; X86.Machine.step (input e b) = some (.next t)) :
    BusStep e b t := h

end Kernel.Proofs.Direct.UserStepBus
