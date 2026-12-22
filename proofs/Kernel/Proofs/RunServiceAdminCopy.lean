import Kernel.Proofs.FlowCertAdminBar
import Kernel.Proofs.RunServiceAdminPath

namespace Kernel.Proofs.Direct.RunService
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open FlowCert
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {b x a : PlatformState}
  {sig : SignalSchedule} {i n head : Nat} {src pc : Addr} {op : Form}
  {z : View} {Q : View → Prop}

namespace AdminPath

theorem localForm (site : SafeSite z pc op) : Local op := by
  intro u v m g
  exact site.base.elim (fun s => s.stable m g) (fun s => s.stable m g)

end AdminPath

end Kernel.Proofs.Direct.RunService
