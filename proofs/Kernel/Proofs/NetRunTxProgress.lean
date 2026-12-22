import Kernel.Proofs.NetRunTxPrepare
import Kernel.Proofs.SlotModelJournalFrame
import Kernel.Proofs.SlotModelTables
import Kernel.Proofs.NetRunTxJournal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Send.Checked
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Layout Kernel.Spec.Guarantees.Definitions

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b u v : PlatformState} {o : StepObs} {k h p n : Nat}
  {live : List Ena.RxCompletion} {x : View} {Q : View → Prop}

structure Step (p : Nat) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (u v : PlatformState) (o : StepObs) : Prop where
  secure : StoreStep p w e sig k u v o
  frame : Frame Untouched u.cpu.external v.cpu.external
  other : u.cpu.RIP ≠ KernelLinkMap.pinned.rxCopyEntryPc

theorem policy : Direct.HighCert.Policy e sig
    (HighCert.Trace DmaRun.InputByte (Log p) w e sig) DmaRun.InputByte
    (RunService.Active e sig b h live) :=
  RunService.Active.slot_policy (log_rx p) (log_ctrl p) fun _ hit => .inl hit.2

theorem pauseStep (hw : valid w) (irq : HighCert.KernelPauseStep w e sig k u v o)
    (other : u.cpu.RIP ≠ KernelLinkMap.pinned.rxCopyEntryPc) :
    Step p w e sig k u v o :=
  ⟨.pause irq,irq.slot.stable.mono (fun _ hp => Inputs.stable hw hp.1),other⟩

end Kernel.Proofs.Direct.SlotModel.NetRun.Send.Checked
