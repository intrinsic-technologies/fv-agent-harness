import Kernel.Proofs.RunServiceCommandAt
import Kernel.Proofs.NicBarConfigBytes
import Kernel.Proofs.EgressRunTxProgrammed

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena
set_option autoImplicit false
set_option maxRecDepth 8192

variable {cfg : Ena.Config} {d : Ena.Device} {m n : Ram}

structure Programmed (cfg : Ena.Config) (d : Ena.Device) (m : Ram) : Prop where
  admin : NicBar.AdminRegs cfg m
  aenq : NicBar.AenqRegs cfg m
  tx : EgressRun.TxProgrammed d
  read : d.ctrl.readRequest = none
  command : ∀ tail, d.ctrl.adminTail = some tail → CommandAt d.adminHead m tail

theorem Programmed.frame (a : Programmed cfg d m) (regs : Frame NicBar.ConfigBytes m n)
    (aq : d.ctrl.adminTail ≠ none → Frame AqRegion m n) : Programmed cfg d n := by
  refine ⟨a.admin.keep regs,a.aenq.keep regs,a.tx,a.read,?_⟩
  intro tail hit
  exact (a.command tail hit).frame (aq (by rw [hit]; intro h; contradiction))

end Kernel.Proofs.Direct.RunService
