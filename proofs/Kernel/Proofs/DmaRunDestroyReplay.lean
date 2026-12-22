import Kernel.Proofs.ServiceReplayAdmin
import Kernel.Proofs.DmaRunWaitingSafe

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open scoped Service
openEnaInternals
openEnaReplay
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem destroyJournal_eq {cfg : Ena.Config} {m : Ram} {d : Ena.Device}
    {i : Ena.Input} {cmd : DestroyCommand}
    (dma : cfg.dma = c6iMetalLayout.nicDma) (regs : NicBar.AdminRegs cfg m)
    (head : d.adminHead = cmd.index) (door : d.ctrl.adminTail = some (cmd.index + 1))
    (owed : d.owedDestroy cfg m = some cmd) (ready : i.adminReady = true) :
    d.checkedDestroyJournal cfg m i = d.destroyJournal cfg m i := by
  have wait : Waiting cfg d m := fun _ pending =>
    ⟨cmd,head,Option.some.inj (pending.symm.trans door),owed⟩
  obtain ⟨count,entry⟩ := wait.safe dma _ door
  let s := withCtrl (beginStep cfg d m) { d.ctrl with adminTail := none }
  have aq : RunIngress.AqLayout cfg m :=
    ⟨regs.aq,by rw [regs.aqCaps]⟩
  have depth : regWord cfg m Reg.acqCaps 4 % 65536 = 32 := by rw [regs.acqCaps]
  have replay := Service.Replay.admin (s := s) i (cmd.index + 1) dma aq regs.acq depth count entry
  rw [Device.checkedDestroyJournal, Ena.Device.destroyJournal, owed, ready]
  change (adminNotify i s (cmd.index + 1)).journal =
    (Physical.adminNotify i (Service.Replay.erase s) (cmd.index + 1)).journal
  rw [replay]
  rfl

end Kernel.Proofs.Direct.DmaRun
