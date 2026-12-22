import Prelude.Bytes.Include
import Prelude.ImageSections
import X86Proofs.VM.Func

namespace Harness.Proofs.KernelSupport.LiftedRing0

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM

def load0Section : Prelude.ImageSection :=
  ⟨0x200000, include_chunked_bytes "load0.bin"⟩

end Harness.Proofs.KernelSupport.LiftedRing0
