import Kernel.Proofs.ProcessFileRegularBlock
import Kernel.Proofs.AssemblyRowPlan
import Kernel.Proofs.AssemblySliceFaultDecision

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold Assembly.Slice
open SlotModel.Schedule (roundSlot)
open SlotModel.SysTransition (procWord AtSchedule)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false

def Carries (P : Ram → Prop) (s : TraceStates) (j l : Nat) : Prop :=
  P (s j).cpu.external → P (s l).cpu.external

def UserTarget (s : TraceStates) (l : Nat) : Prop := (s l).cpu.CPL = 3

def ScanFrame (P : Ram → Prop) : Prop :=
  ∀ {m n}, Frame (fun p => 0x20d1f0 ≤ p.toNat ∧ p.toNat < 0x62a9f0) m n → P m → P n

def RetryRow (P : Ram → Prop) (nr : Addr) : Prop :=
  ∀ {w e sig b u ret idle first n flag k x j a t},
    ParkHandler w e sig b u ret idle first n flag k x j a →
    procWord (roundSlot first n) x.cpu.external 14 = nr →
    CoveredPrefix e sig b t → j ≤ t → UserTarget (traceWith e sig b) t →
    Carries P (traceWith e sig b) j t ∨
      ∃ m l y, j < l ∧ l < t ∧ Carries P (traceWith e sig b) j l ∧
        ParkReturn w e sig b u ret idle flag nr j a m l y

def AfterFresh (P : Ram → Prop) : Prop :=
  ∀ {w e sig b j i m x l}, PhysicalEntry LiveQueueVisits w e sig b j i →
    ExecFreshReady w e sig b i m x →
    CoveredPrefix e sig b l → NextUser (traceWith e sig b) j l → j < m → m ≤ l →
    P x.cpu.external → P (traceWith e sig b l).cpu.external

def AfterExit (P : Ram → Prop) : Prop :=
  ∀ {w e sig b j i m x l}, PhysicalEntry LiveQueueVisits w e sig b j i →
    WaitingScan w e sig b m x none 0x2070b2 → AtSchedule (view x) →
    CoveredPrefix e sig b l → NextUser (traceWith e sig b) j l → j < m → m ≤ l →
    P x.cpu.external → P (traceWith e sig b l).cpu.external

def AfterFault (P : Ram → Prop) : Prop :=
  ∀ {w e sig b j i n m x l}, PhysicalEntry LiveQueueVisits w e sig b j i →
    WaitingScan w e sig b m x none 0x20749b →
    FaultDecision w e sig b j (traceWith e sig b j) (traceWith e sig b (j+1)) i n m x →
    CoveredPrefix e sig b l → NextUser (traceWith e sig b) j l → j < m → m ≤ l →
    P x.cpu.external → P (traceWith e sig b l).cpu.external

end Kernel.Proofs.Direct.ProcessFiles.Regular
