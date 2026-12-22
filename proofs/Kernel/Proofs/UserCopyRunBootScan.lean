import Kernel.Proofs.UserCopyRunBootSites
import Kernel.Proofs.UserCopyRunBootRead

namespace Kernel.Proofs.Direct.LoaderBoundary.Direction
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

boundary_direction UserCopy.Boot.Leaf.finish
boundary_direction UserCopy.Boot.Leaf.probe
boundary_direction UserCopy.Boot.Leaf.advance
boundary_direction UserCopy.Boot.Leaf.scan
boundary_direction UserCopy.Boot.Leaf.prepare
boundary_direction UserCopy.Boot.Leaf.align
boundary_direction UserCopy.Boot.Leaf.check_table
boundary_direction UserCopy.Boot.Leaf.check_upper
boundary_direction UserCopy.Boot.Leaf.check_large
boundary_direction UserCopy.Boot.Leaf.check_high
end Kernel.Proofs.Direct.LoaderBoundary.Direction
