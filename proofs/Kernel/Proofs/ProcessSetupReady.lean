import Kernel.Proofs.ProcessFilesInitial

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSetup
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
set_option autoImplicit false

structure SetupReady (x : PlatformState) : Prop where
  initial : ProcessFiles.Initial x.cpu.external
  fsCap : Transport.procField ProcessView.link x 1 ProcessView.link.procFsCapOff = 1
  uid : Transport.procField ProcessView.link x 1 ProcessView.link.procUidOff = 2

end Kernel.Proofs.Direct.ProcessSetup
