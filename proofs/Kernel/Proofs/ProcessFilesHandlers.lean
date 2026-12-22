import Kernel.Proofs.ProcessFilesWords

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open SlotModel.SysTransition (IssuedCall)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open ProcessView.Files (Number Applied)
set_option autoImplicit false

def EffectFor (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (num : Nat) : Prop :=
  let s := traceWith e sig b
  ∀ {i j t}, Booted pin w e b → CoveredPrefix e sig b t →
    ProcessView.Call pin s i j → (s j).cpu.GPR[0].toNat = num →
    Number (s j) i → Applied s j t → ProcessView.Files.Effect s i j t

def WordsFor (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (num : Nat) : Prop :=
  let s := Checked.Execution.traceWith e sig b
  ∀ {i j n ip l}, PhysicalEntry LiveQueueVisits w e sig b j i →
    IssuedCall w e sig b j i n ip → (regRax (s j).cpu).toNat = num →
    Number (s j) i → j < l → (s l).cpu.CPL = 3 → FileWords w e sig b i j l

structure HistoryFor (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (num : Nat) : Prop where
  applied : EffectFor w e sig b num
  dispatched : let s := traceWith e sig b
    ∀ {i j l}, Booted pin w e b → CoveredPrefix e sig b l →
      ProcessView.Call pin s i j → (s j).cpu.GPR[0].toNat = num →
      Number (s j) i → j < l → (s l).cpu.CPL = 3 → ∃ t < l, Applied s j t
  returned : let s := traceWith e sig b
    ∀ {i j l}, Booted pin w e b → CoveredPrefix e sig b l →
      ProcessView.Call pin s i j → (s j).cpu.GPR[0].toNat = num →
      Number (s j) i → ProcessView.Next s i j l →
      ∃ t < l, Applied s j t ∧ (s l).cpu.GPR[0] = (s t).cpu.GPR[0] ∧
        ProcessView.Unchanged i (s t) (s l)

end Kernel.Proofs.Direct.ProcessFiles
