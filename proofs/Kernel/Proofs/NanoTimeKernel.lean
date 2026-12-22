import Kernel.Proofs.HighCertKernelPlan
import Kernel.Proofs.NanoTimeHighSample
import Kernel.Proofs.ScheduleRunFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.Schedule (OutsideTF procTF_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {b₀ b : PlatformState} {i j n : Nat} {J : Addr → UInt8 → Prop}
variable {x y : View} {Q : View → Prop} {u : Fin 16} {s ret code ip : Addr}

abbrev Secure (J : Addr → UInt8 → Prop) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) := HighCert.KernelSecure (fun _ => False) J w e sig

theorem kernelRun (handler : KernelHandler w e sig) (h : HighCert.Ready w e b)
    (state : KernelState b) (safe : HighCert.Protects w J)
    (proof : HighCert.Guarded w (fun _ => False) J n x Q)
    (same : Direct.HighCert.Matches (fun _ => False) x (view b))
    (fr : Frame (Resume.StableByte w) x.ram b.cpu.external) :
    Resume.PlanCost e sig (Secure J w e sig) n i b
      (fun _ c => HighCert.KernelResult (fun _ => False) w e b Q c) :=
  (proof.followKernel handler h state same fr safe noDmaReads (i := i) trivial).weaken
    (fun post => post.2)

theorem kernelFollow (handler : KernelHandler w e sig) (h : HighCert.Ready w e b)
    (state : KernelState b) (safe : HighCert.Protects w J) (proof : Cert n x Q)
    (same : Direct.HighCert.Matches (fun _ => False) x (view b))
    (fr : Frame (Resume.StableByte w) x.ram b.cpu.external) :
    Resume.PlanCost e sig (Secure J w e sig) n i b
      (fun _ c => HighCert.KernelResult (fun _ => False) w e b Q c) :=
  kernelRun handler h state safe (.ofDirect proof) same fr

end Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
