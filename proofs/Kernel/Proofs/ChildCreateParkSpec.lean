import Kernel.Proofs.ChildCreateApproachSpec
import Kernel.Proofs.ProcessSwitchReadyPick

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
namespace Kernel.Proofs.Direct.ChildCreate
open X86.Machine Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Statement
open Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold (ParkEntry ParkHandler ParkReturn)
open SlotModel.Schedule (stateWord roundSlot)
open SlotModel.SysTransition (procWord)

def ParkChannels : Prop :=
  ∀ {w e sig b u ret idle flag nr j a m r y},
    ParkReturn w e sig b u ret idle flag nr j a m r y →
    FsRun.SameChannels a.cpu.external y.cpu.external

def RetryCut (p : Fin 16) (P : PlatformState → Prop) : Prop :=
  ∀ {w e sig b u ret idle first n flag k x l},
    ParkEntry w e sig b u ret idle first n flag k x →
    stateWord x.cpu.external p = 1 → P x → k ≤ l → (traceWith e sig b l).cpu.CPL = 3 →
    ∃ j a m r y, k < j ∧ j < r ∧ r ≤ l ∧
      ParkHandler w e sig b u ret idle first n flag k x j a ∧
      ParkReturn w e sig b u ret idle flag (procWord (roundSlot first n) x.cpu.external 14)
        j a m r y ∧ P y

def RetryExclusive : Prop := ∀ row, RetryCut 1 (fun x => Exclusive x row)

structure ScanInvariant (p : Fin 16) (P : PlatformState → Prop) : Prop where
  tables : ∀ {x y : PlatformState}, Frame FsRun.TableBytes x.cpu.external y.cpu.external →
    P x → P y
  retried : RetryCut p P

end Kernel.Proofs.Direct.ChildCreate
