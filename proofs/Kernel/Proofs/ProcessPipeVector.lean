import Kernel.Proofs.FamilyVectorIOWriteTop
import Kernel.Proofs.ProcessPipeCallAttribution

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVector
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.Direct.ProcessPipeCall (selected)
open Kernel.Proofs.Direct.SlotModel.VectorIO
set_option autoImplicit false
set_option maxRecDepth 8192

def Source (i : Slot) (x : View) (write : Bool) : Check := fun t a c _ =>
  ∀ s : TraceStates, s t = a → s (t+1) = c →
    ∀ k p wr data, Commit s k t p wr data →
      wr = write ∧ selected x.ram i x.regs[6] p write

def CheckAt (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (C : Prop)
    (J : Addr → UInt8 → Prop) (i : Slot) (x : View) (write : Bool)
    (u : Nat) (a : PlatformState) : Check := fun t y z o =>
  SegCheck w e sig C J u a t y z o ∧ Source i x write t y z o

def ReadPlan : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
    {i : Slot} {sp ret : Addr} {u : Nat} {a : PlatformState},
    EnvValid c6iMetalLayout e → Caller sp ret (view a) → Env i sp (view a) →
    (C → i ≠ 0) → SlotModel.HighCert.Ready w e a → SlotModel.Trap.Segments a →
    FsRun.RuntimeTables w a.cpu.external → HighCopy.PoolBacked a.cpu.external →
    Direct.SysTransition.kernelCode a.cpu.CS →
    ∃ n, 0 < n ∧ Resume.PlanCost e sig
      (CheckAt w e sig C (SlotModel.UserCopy.Bulk.slotStores true i) i (view a) false u a) n u a
      (fun _ c => SlotModel.HighCert.TrapResult NoDev w e a (ReadvDoneS w sp ret (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS)

def WritePlan : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
    {i : Slot} {sp ret : Addr} {u : Nat} {a : PlatformState},
    EnvValid c6iMetalLayout e → Writev.Caller sp ret (view a) → Env i sp (view a) →
    0x1220070 ≤ sp.toNat → (C → i ≠ 0) → SlotModel.HighCert.Ready w e a → SlotModel.Trap.Segments a →
    FsRun.RuntimeTables w a.cpu.external → SlotModel.DwordCompare.Write.Resources a.cpu.external →
    Direct.SysTransition.kernelCode a.cpu.CS →
    ∃ n, 0 < n ∧ Resume.PlanCost e sig
      (CheckAt w e sig C (SlotModel.HighCopy.PoolLog w) i (view a) true u a) n u a
      (fun _ c => SlotModel.HighCert.TrapResult NoDev w e a (Writev.WritevDone w sp ret (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS)

def Origin : Prop :=
  ∀ {s : TraceStates} {i : Slot} {k j t : Nat} {p : Rings.Pipe} {write wr : Bool}
    {data : List UInt8} {x : View} {o : StepObs},
    FirstUser s k → Transport.initialTopology link s k → k ≤ j → j < t →
    Call pin s i j → nr s j = scalar write + 2 → FsRun.Balanced (s j).cpu.external →
    x.regs[6] = (s j).cpu.GPR[7] →
    (∀ q, selected x.ram i (s j).cpu.GPR[7] q write →
      selected (s j).cpu.external i (s j).cpu.GPR[7] q write) →
    Away s i j (t+1) → pid s t i = pid s j i →
    Source i x write t (s t) (s (t+1)) o → Commit s k t p wr data →
    Issuer pin s k t p wr data i j

structure VectorPlans : Prop where
  read : ReadPlan
  write : WritePlan
  origin : Origin

end Kernel.Proofs.Direct.ProcessPipeVector
