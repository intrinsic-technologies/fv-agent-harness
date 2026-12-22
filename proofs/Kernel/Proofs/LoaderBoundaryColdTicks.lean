import Kernel.Proofs.LoaderBoundaryColdBacking
import Kernel.Proofs.Assembly
import Kernel.Proofs.LoaderBoundaryDmaLaunch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.LoaderBoundary
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Registry
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c model : PlatformState} {i j n : Nat} {o : StepObs} {R : Resume.Post}

theorem coldTick (s : BootPair.Paired w e sig (ControlledCold w e sig) i b c o) :
    Assembly.Tick w e sig model i b c o := by
  obtain ⟨⟨step,control⟩,replay⟩ := s
  have dma : DmaTracked RoleWrites w e sig i b c o := step.1.1.1
  exact ⟨dma.priv,control,dma.1.run,replay,.inl dma.1.2.uart⟩

end Kernel.Proofs.Direct.LoaderBoundary
