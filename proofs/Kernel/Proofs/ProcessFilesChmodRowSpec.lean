import Kernel.Proofs.ProcessFilesChmodWords
import Kernel.Proofs.ProcessFileRegularResult

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86.Machine Kernel.Spec Kernel.Spec.Platform
open SlotModel.FsRun.FamilyFiles (chmodUpdate)
open SlotModel.SysSeek (ReadByte)
set_option autoImplicit false

abbrev ChmodStop : Result := ChmodAt (fun _ => True)

def ChmodPreserved : Prop :=
  ∀ {P : Ram → Prop}, (∀ {m n}, Frame ReadByte m n → P m → P n) →
    (∀ {m u}, u < 256 → ∀ arg, P m → P (chmodUpdate m u arg)) →
    AtResult P ChmodStop

end Kernel.Proofs.Direct.ProcessFiles.Regular
