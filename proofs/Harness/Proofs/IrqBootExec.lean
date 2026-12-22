import Harness.Proofs.IrqReleaseDerive
import Harness.Proofs.BootExec

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 120000000

namespace JobChannel.HTTPS.Agent

derive_irq Release.StorageTrace.state, Release.bootStorageRefinement,
  Release.BootReadAccess.read, Release.BootAbort.exitAccess,
  Release.BootExecAccess.services, Release.wiredExecFromBoot, Release.bootExec
derive_irq Release.BootExec.services, Release.BootExec.execute, Release.BootExec.storage,
  Release.BootStorageRefinement.read, Release.BootStorageRefinement.write

end JobChannel.HTTPS.Agent
