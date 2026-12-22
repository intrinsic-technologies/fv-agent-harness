import Kernel.Proofs.ProcessPipeCallEntry
import Kernel.Proofs.ProcessSwitchRetry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PipeRetry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open RunGuardCold ProcessPipeCall ProcessSwitch
open SlotModel.Schedule (roundSlot)
open SlotModel.SysTransition (procWord)
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
set_option autoImplicit false
set_option maxRecDepth 8192

def BlockedEndpoint : Prop :=
  ∀ {w e sig b u ret idle first n flag d x t a j ip},
    ParkHandler w e sig b u ret idle first n flag d x t a →
    let i := roundSlot first n
    let s := traceWith e sig b
    j < d → Away s i j t → nr s j < 4 →
    SavedIssue w e sig b j i ip (regRax (s j).cpu) 2 x →
    ∀ p wr, Endpoint s i j p wr ↔
      selected a.cpu.external i (s j).cpu.GPR[7] p wr ∧ Transport.bootPipe link s t p.val

def ScalarRetry : Prop :=
  ∀ {w e sig b k j i ip d x p wr l},
    ParkedCaller w e sig b i d x →
    let s := traceWith e sig b
    Waiting w e sig b j i ip (regRax (s j).cpu) 2 j x →
    j < d → d ≤ l → FirstUser s k → CoveredPrefix e sig b l → Next s i j l →
    ScalarIssue s k i j p wr →
    ∃ t r, d < t ∧ t < r ∧ r < l ∧ (s r).cpu.GPR[0] ≠ kBlock ∧
      AttemptEntry s i j t p ∧ AttemptPrefix s k i j t r p wr ∧
      AttemptReturn s i r l ∧ AttemptResult s k i j t r l p wr

end Kernel.Proofs.Direct.PipeRetry
