import Kernel.Proofs.PortCodecResponse
import Kernel.Proofs.Assembly

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PortCodec
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {model b c : PlatformState} {k : Nat} {o : StepObs}

theorem ResponsePost.finish (h : ResponsePost w e sig model k c) :
    RunControl c ∧ Assembly.Stop w e sig model k c := by
  obtain ⟨_,_,_,_,out,ready,_⟩ := h
  refine ⟨⟨?_,out.boot.read.ready.cpu.masked⟩,.response out ready⟩
  intro _
  rw [out.boot.read.pc]
  unfold inText
  decide

theorem KernelEarly.tick (h : KernelEarly w e sig k b c o) :
    Assembly.Tick w e sig model k b c o :=
  ⟨h.1,h.2.1.2.1,h.2.1.1,h.2.2,.inl h.2.1.2.2⟩

end Kernel.Proofs.Direct.PortCodec
