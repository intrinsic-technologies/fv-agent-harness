import Kernel.Proofs.DmaRunAdvance
import Kernel.Proofs.DmaRunDoorPending
import Kernel.Proofs.EgressRunTxTransport
import Kernel.Proofs.EgressRunRegisters
import Kernel.Proofs.DmaRunDoorView

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
set_option autoImplicit false
set_option maxRecDepth 8192

variable {e : PlatformEnv} {sig : SignalSchedule} {k : Nat} {x y : PlatformState}
  {o : StepObs} {cfg : Ena.Config} {d : Ena.Device} {m n : Ram}

def KernelReady (e : PlatformEnv) (x : PlatformState) (m : Ram) : Prop :=
  x.nic.dev.ctrl.adminTail ≠ none →
    NicBar.AdminRegs x.nic.cfg m ∧ EgressRun.TxProgrammed x.nic.dev ∧
      ServiceTargets x.nic.cfg x.nic.dev m (e.nicInput x.stepNum)

def KernelCheck (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k x _ _ => ∀ t, BusStep e (raiseSignal (sig k) x) t → KernelReady e x t.external.ram

theorem KernelCheck.of_targets (admin : NicBar.AdminRegs x.nic.cfg x.cpu.external)
    (tx : EgressRun.TxProgrammed x.nic.dev) (reg : EgressRun.RegisterStep e sig k x y o)
    (targets : ∀ {t}, BusStep e (raiseSignal (sig k) x) t →
      ServiceTargets x.nic.cfg x.nic.dev t.external.ram (e.nicInput x.stepNum)) :
    KernelCheck e sig k x y o :=
  fun _ bus _ => ⟨admin.keep (reg.cpu bus.ram),tx,targets bus⟩

theorem Waiting.data (wait : Waiting cfg d m) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (events : ∀ u ∈ barEvents cfg n, DataDoor u)
    (guarded : d.ctrl.adminTail ≠ none →
      Frame InputByte m n ∧ NicBar.AdminRegs cfg n ∧ EgressRun.TxProgrammed d) :
    TeardownPending (captureStep cfg d n) := by
  let a := captureStep cfg d n
  have eq : kernelView a.nic = kernelView d := Doors.data d events
  have same := congrArg adminView eq
  have view : adminView a.nic = adminView d := same
  have safe : ∀ u ∈ barEvents cfg n, u.offset ≠ Reg.devCtl := by
    intro u hu
    rcases events u hu with h | h <;> rw [h] <;> decide
  intro tail live
  have old : d.ctrl.adminTail = some tail :=
    (congrArg (fun v => v.ctrl.adminTail) view).symm.trans live
  obtain ⟨input,regs,tx⟩ := guarded (by simp [old])
  obtain ⟨c,head,next,owed⟩ := wait tail old
  have bytes : Frame InputByte m a.ram := input.trans (capture_inputs cfg d n).2
  exact TeardownAt.ofOwed a dma (regs.keep (EgressRun.capture_config d safe))
    ((congrArg Ena.Device.adminHead view).trans head) next
    ((owed_same dma view bytes).trans owed) (tx.capture cfg n safe).stopped

end Kernel.Proofs.Direct.DmaRun
