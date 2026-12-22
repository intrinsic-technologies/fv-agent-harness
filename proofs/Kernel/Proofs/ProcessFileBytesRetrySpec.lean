import Kernel.Proofs.ProcessFileBytesPeers
import Kernel.Proofs.ProcessSwitchRetry
import Kernel.Proofs.KernelTables.RuntimeFdTables

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open Kernel.Proofs.KernelObjects.FdPipe (slotNumber)
open Kernel.Proofs.KernelObjects.Ramfs (ofKind ofObj)
open RunGuardCold ProcessSwitch
open SlotModel.Schedule (stateWord roundSlot)
open SlotModel.SysTransition (procWord)
set_option autoImplicit false

def Blocked (x : PlatformState) (i : Slot) : Prop :=
  stateWord x.cpu.external i = 2 ∧ (procWord i x.cpu.external 14).toNat < 4

def AtScan (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (d : Nat) (x : PlatformState) : Prop :=
  let s := traceWith e sig b
  ∀ i, Blocked x i → ∃ j ip, j < d ∧ Away s i j d ∧
    SavedIssue w e sig b j i ip (regRax (s j).cpu) 2 x ∧
    (nr s j ∈ [1,3] → ¬ ∃ (f : Fin 32) (o : Fin 128),
      (s j).cpu.GPR[7] = bump f.val ∧ slotNumber (s j).cpu.external i f = o.val + 1 ∧
        ofKind (s j).cpu.external o.val = 1)

def UserScans : Prop :=
  ∀ {w e sig b d}, Booted pin w e b → CoveredPrefix e sig b d →
    (traceWith e sig b d).cpu.CPL = 3 → AtScan w e sig b d (traceWith e sig b d)

def ScanBound : Prop :=
  ∀ {w e sig b k x l}, CoveredPrefix e sig b l → (traceWith e sig b l).cpu.CPL = 3 →
    Approach w e sig b k x → AtScan w e sig b k x → k ≤ l →
    (∀ r, k ≤ r → r < l → (traceWith e sig b r).cpu.CPL ≠ 3) →
    Preserves (traceWith e sig b) k l ∧ AtScan w e sig b l (traceWith e sig b l)

def RetryBindings : Prop :=
  ∀ {w e sig b u ret idle first n flag d x t a j ip},
    ParkHandler w e sig b u ret idle first n flag d x t a →
    let i := roundSlot first n
    let s := Execution.traceWith e sig b
    j < d → Away s i j t → nr s j < 4 →
    SavedIssue w e sig b j i ip (regRax (s j).cpu) 2 x →
    a.cpu.GPR[6] = (s j).cpu.GPR[7] ∧
    (∀ f, slotNumber a.cpu.external i f = slotNumber (s j).cpu.external i f) ∧
    ∀ (f : Fin 32) (o : Fin 128), slotNumber a.cpu.external i f = o.val + 1 →
      ofKind a.cpu.external o.val = ofKind (s j).cpu.external o.val ∧
      ofObj a.cpu.external o.val = ofObj (s j).cpu.external o.val

def WriteRetry : Prop :=
  ∀ {w e sig b u ret idle first n flag d x t a},
    ParkHandler w e sig b u ret idle first n flag d x t a →
    AtScan w e sig b d x →
    let i := roundSlot first n
    (procWord i x.cpu.external 14).toNat ∈ [1,3] →
    ∀ (f : Fin 32) (o : Fin 128), a.cpu.GPR[6] = bump f.val →
      slotNumber a.cpu.external i f = o.val + 1 → ofKind a.cpu.external o.val ≠ 1

end Kernel.Proofs.Direct.ProcessFileBytes
