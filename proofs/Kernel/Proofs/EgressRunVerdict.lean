import Kernel.Proofs.EgressRunPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.EgressRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b₀ root b : PlatformState} {i : Nat} {x y : View} {s : Addr}

def decisionCost (x : View) (s : Addr) := 2 + if x.regs[0] = 0 then 0 else cost x s

def Decision (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b₀ root : PlatformState)
    (x : View) (s : Addr) (i : Nat) : Resume.Post :=
  fun j c =>
    if x.regs[0] = 0 then
      ∃ y : View, y.pc = 0x2095bf ∧ y.regs = x.regs ∧ y.ram = x.ram ∧ Point w e sig b₀ root y j c
    else Result w e sig b₀ root x s i j c

omit [Kernel.Proofs.NetworkConfig] in
theorem same_call (s : Addr) (regs : y.regs = x.regs) (ram : y.ram = x.ram) :
    cost y s = cost x s ∧ ∀ z, Returned y s z → Returned x s z := by
  cases x
  cases y
  dsimp only at regs ram
  cases regs
  cases ram
  exact ⟨rfl,fun _ h => ⟨h.pc,h.ax,h.regs,h.ram⟩⟩

end Kernel.Proofs.Direct.SlotModel.EgressRun
