import Kernel.Proofs.DwordCompareWriteResources
import Kernel.Proofs.SlotModelHistoryCut
import Kernel.Proofs.PrepCopyPipePhysical
import Kernel.Proofs.HighCertTrap
import Kernel.Proofs.FsRunRecords

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.FsRun (Records RuntimeTables)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtDispatchEntry IssuedCall RequestStep)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (Step Scheduled Cut pid)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {b a c : PlatformState} {j k l n t : Nat} {p ip r : Addr} {o : StepObs}

theorem layoutByte.records (h : layoutByte p) : Records p := by
  have := h.bounds
  unfold Records
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem Resources.issued (h : Resources a.cpu.external)
    (call : UserRun.Issued w e sig b j a i n ip c) : Resources c.cpu.external := by
  refine h.keep (call.frame.mono fun _ hp => hp.records.input) ?_
  intro q _ old
  let x := raiseSignal (sig j) a
  let u := UserRun.callResult (input e x) n ip
  have ram : u.external.ram = x.cpu.external :=
    congrArg Uart.Bus.ram (UserRun.callResult_regs (input e x) n ip).2.1
  have same := ram.trans (raised_fields (sig j) a).2.2.2.2.1
  rw [call.result,Service.complete_byte]
  cases Service.lastStore (complete e x u).2.deviceJournal q with
  | some => rfl
  | none => exact same.symm ▸ old

theorem Resources.kernel (h : Resources a.cpu.external) (hw : valid w)
    (edge : Edge e sig k a c o) (step : KernelChecked w e sig k a c o) :
    Resources c.cpu.external := by
  refine h.keep ((Direct.PrepCopy.Pipe.lowFrame step).mono ?_)
    (fun q _ => SlotModel.HighCert.replayPresent edge step.replays q)
  intro q hp
  refine ⟨Direct.Inputs.stable hw hp.records.input,?_⟩
  intro used
  have := used.bounds
  have := hp.bounds
  omega

theorem Resources.span (h : Resources a.cpu.external) (hw : valid w)
    (path : Span e sig (KernelChecked w e sig) k a l c) : Resources c.cpu.external :=
  path.fold (fun _ z => Resources z.cpu.external) h
    fun _ _ _ _ before edge step => before.kernel hw edge step

end Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
