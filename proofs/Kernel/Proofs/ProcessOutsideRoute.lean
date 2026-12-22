import Kernel.Proofs.ProcessFilesRouted

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Guarantees
open Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedCall)
open SlotModel.SysTransition.Driver
open ProcessFiles
set_option autoImplicit false

def WithMetadata (P : Check) : Check := fun k a c o =>
  P k a c o ∧ Frame FsRun.Metadata a.cpu.external c.cpu.external

def Route : Prop :=
  ∀ {w e sig b j i n ip num}, IssuedCall w e sig b j i n ip →
    (regRax (traceWith e sig b j).cpu).toNat = num → num < 34 →
    Resume.PrefixPlan e sig (WithMetadata (Prior (Framed.Prefix w e sig)))
      (j+1) (traceWith e sig b (j+1)) (Routed w e sig b j i ip num)

end Kernel.Proofs.Direct.ProcessOutside
