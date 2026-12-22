import Kernel.Proofs.PipeRetryScan
import Kernel.Proofs.ProcessSwitchCallResult

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PipeRetry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open RunGuardCold ProcessPipeCall ProcessSwitch
open SlotModel.Schedule (roundSlot stateWord)
open SlotModel.SysTransition (procWord)
set_option autoImplicit false
set_option maxRecDepth 8192

abbrev Awaiting (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Slot) (ip : Addr) :=
  Waiting w e sig b j i ip (regRax (traceWith e sig b j).cpu) 2 j

structure WaitingScans : Prop where
  retry : ∀ {w e sig b u ret idle first n flag k x l},
    ParkEntry w e sig b u ret idle first n flag k x →
    k ≤ l → (Checked.Execution.traceWith e sig b l).cpu.CPL = 3 →
    ∃ t a m r y, k < t ∧ t < r ∧ r ≤ l ∧
      ParkHandler w e sig b u ret idle first n flag k x t a ∧
      ParkReturn w e sig b u ret idle flag (procWord (roundSlot first n) x.cpu.external 14)
        t a m r y ∧ NoDoorbell e sig b k r ∧
      ∀ v, v ≠ roundSlot first n → Frame (UserState.Reads v) x.cpu.external y.cpu.external
  step : ∀ {w e sig b j i ip x l k v u ret}, Awaiting w e sig b j i ip x →
    User (Checked.Execution.traceWith e sig b) l i → k ≤ l → i ≠ v →
    ParkFacts w e sig b u ret false k x → ParkChoice v ret (view x) →
    stateWord x.cpu.external v = 1 → PeerStep w e sig b (Awaiting w e sig b j i ip) k l
  visit : ∀ {w e sig b i j ip t v l}, Booted pin w e b → CoveredPrefix e sig b l →
    Next (traceWith e sig b) i j l → j < t → t < l → i ≠ v → KernelVisit w e sig b t v →
    Awaiting w e sig b j i ip (Checked.Execution.traceWith e sig b (t+1)) →
    PeerCut w e sig b (Awaiting w e sig b j i ip) t l

end Kernel.Proofs.Direct.PipeRetry
