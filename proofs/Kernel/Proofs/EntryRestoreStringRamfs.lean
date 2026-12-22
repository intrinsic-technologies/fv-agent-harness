import Kernel.Proofs.RoleLoaderJournalFrames
import Kernel.Proofs.RamfsAssembleRun

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.LoaderBoundary.Direction
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

boundary_direction NicExec.GuardCert.storeRip
boundary_direction Ramfs.enter
boundary_direction Ramfs.NameLoop.run
boundary_direction Ramfs.secret
boundary_direction Ramfs.keyFile
boundary_direction Ramfs.workDir
boundary_direction Ramfs.guardedBlocks
boundary_direction Ramfs.tail
boundary_direction Ramfs.Published.finish
boundary_direction Ramfs.run

end Kernel.Proofs.Direct.LoaderBoundary.Direction
