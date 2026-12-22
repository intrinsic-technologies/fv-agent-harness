import Kernel.Proofs.ProcessSetupScalarClose
import Kernel.Proofs.ProcessSetupScalarDup
import Kernel.Proofs.ProcessSetupScalarIO
import Kernel.Proofs.ProcessSetupScalarPipe
import Kernel.Proofs.ProcessSetupScalarSeek
import Kernel.Proofs.ProcessSetupScalarStat

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSetup
open Kernel.Proofs.Checked.Execution Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem serviceScalarOf (tables : DispatchTables) (reply : ServiceReply)
    (answer : ServiceNonblocking) : ServiceScalar := by
  intro w e sig b k j l n ip sv call nr
  let a := (regRax (traceWith e sig b j).cpu).toNat
  have cases : a = 0 ∨ a = 1 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 27 ∨ a = 28 ∨ a = 29 := by
    dsimp only [a]
    omega
  rcases cases with h|h|h|h|h|h|h|h
  · exact serviceRead tables reply sv call (BitVec.eq_of_toNat_eq h)
  · exact serviceWrite tables reply sv call (BitVec.eq_of_toNat_eq h)
  · exact serviceClose sv call (BitVec.eq_of_toNat_eq h)
  · exact serviceSeek sv call (BitVec.eq_of_toNat_eq h)
  · exact serviceFstat tables answer sv call (BitVec.eq_of_toNat_eq h)
  · exact servicePipe sv call (BitVec.eq_of_toNat_eq h)
  · exact serviceDup sv call h
  · exact serviceFcntl sv call (BitVec.eq_of_toNat_eq h)

end Kernel.Proofs.Direct.ProcessSetup
