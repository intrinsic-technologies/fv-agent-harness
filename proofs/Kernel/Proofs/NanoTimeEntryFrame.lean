import Kernel.Proofs.NanoTimeSlotFrame
import Kernel.Proofs.SysTransitionDebug
import Kernel.Proofs.UserRunIssued

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open Direct.SlotModel.SysTransition (debugOutput)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {model b c d : PlatformState} {u : Fin 16} {ip va p : Addr}
variable {i j k h n : Nat} {m m' m'' : Ram}

structure EntryFrame (m m' : Ram) : Prop where
  inputs : Frame Inputs m m'
  slots : ∀ u, Frame (c6iMetalLayout.slotRange u).contains m m'

theorem EntryFrame.call (hw : valid w) (a : UserRun.Issued w e sig model j b u n ip c)
    (pre : Service.Precise w b) : EntryFrame b.cpu.external c.cpu.external := by
  refine ⟨a.frame,?_⟩
  let x := raiseSignal (sig j) b
  let t := UserRun.callResult (input e x) n ip
  have ram : t.external.ram = x.cpu.external :=
    congrArg Uart.Bus.ram (UserRun.callResult_regs (input e x) n ip).2.1
  have cpu : Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) x.cpu.external t.external.ram := by
    rw [ram]
    exact .refl _
  have svc := (Service.precise (e := e) (t := t) hw (pre.raise (sig j)) cpu).1
  have same : t.external.ram = b.cpu.external := ram.trans (raised_fields (sig j) b).2.2.2.2.1
  rw [same] at svc
  rw [a.result]
  exact fun v => svc.mono fun x hx => (slot_outside hw v x hx).1.2

end Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
