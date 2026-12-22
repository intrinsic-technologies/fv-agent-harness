import Kernel.Proofs.ChildRowStep
import Kernel.Proofs.ProcessPipeCallLocal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ChildRow
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.PrepCopy
open Kernel.Proofs.Direct.SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192

def Decrease (p : Fin 16) : Check := fun t a c _ =>
  ∀ s : TraceStates, s t = a → s (t+1) = c → ∀ q,
    word s q (t+1) 16 ≠ word s q t 16 →
      word s q (t+1) 16 < word s q t 16 ∧ q = p

def CommitCheck (C : Prop) (K : Addr → Prop) (J : Addr → UInt8 → Prop)
    (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (p : Fin 16) (j : Nat) (start : PlatformState) : Check := fun t a c o =>
  ConsumeSlot C K J w e sig p j start t a c o ∧
    LocalRowEdge w e sig j start t a c o ∧ Decrease p t a c o

def ReadCommit : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {C : Prop} {K : Addr → Prop} {J : Addr → UInt8 → Prop} {x : View}
    {p : Fin 16} {j n : Nat} {a : PlatformState} {test : CopyGuard.Caller.Test},
    ReadAvoid K p → SlotModel.Trap.Handler w e sig → Direct.HighCert.Protects w J →
    SlotModel.HighCert.Ready w e a → SlotModel.Trap.Segments a →
    Direct.HighCert.Matches (fun _ => False) x (view a) →
    Frame (Resume.StableByte w) x.ram a.cpu.external →
    Direct.SysTransition.kernelCode a.cpu.CS → ConsumeEntry p n x →
    (∀ {k : Nat} {y : PlatformState}, SlotModel.StackCopy.awayEntries y.cpu.RIP = true →
      test e sig k y) →
    CopyGuard.Caller.PlanCost test e sig (CommitCheck C K J w e sig p j a) 6 j a
      (fun _ c => SlotModel.HighCert.TrapResult (fun _ => False) w e a
        (Pipe.ConsumePost p n x) c ∧ Direct.SysTransition.kernelCode c.cpu.CS)

end Kernel.Proofs.Direct.ChildRow
