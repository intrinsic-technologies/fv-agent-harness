import Kernel.Proofs.ScheduleRunParkApproach
import Kernel.Proofs.ScheduleRunWaitingPoll
import Kernel.Proofs.AssemblyRowPlan

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (CheckedTick PeerReply Costed RestCosted ScanStop)
open SlotModel.Schedule (roundSlot switchRetry stateWord OutsideScan IdleOutside IdlePoll
  ScanWords scanTop Tried scanFirst roundCost)
open SlotModel.FaultDispatch (idle_scan idleEntryCert idleRepeatCert)
open SlotModel.FaultDispatch.PrepCleanup (RootRich)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {u : Option (Fin 16)} {ret : Addr} {k first n : Nat} {idle : Bool}

theorem parkNoneCert {a : View}
    (pc : a.pc = 0x208606) (sp : a.regs[4] = scanTop idle)
    (stack : ScanWords idle first ret a.ram) :
    Registry.PC.Journal.Cert (10 + if idle then 4 else 10) a
      (fun y => IdlePoll ret y ∧ Frame OutsideScan a.ram y.ram) := by
  have pop := Registry.PC.Journal.Checked.SlotModel.Schedule.scan_none pc sp stack
  refine Registry.PC.Journal.Cert.bind (m := if idle then 4 else 10) pop ?_
  rintro z ⟨out,same⟩
  rw [← same]
  cases idle
  · exact idleEntryCert out
  exact idleRepeatCert out

end Kernel.Proofs.Direct.RunGuardCold
