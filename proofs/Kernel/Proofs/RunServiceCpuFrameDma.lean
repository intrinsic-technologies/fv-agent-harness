import Kernel.Proofs.RunServicePreserves

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def CpuDma (e : PlatformEnv) (sig : SignalSchedule) (k : Nat) (x : PlatformState) : Prop :=
  ∃ m, retiredMemory e (raiseSignal (sig k) x) = some m ∧
    Frame c6iMetalLayout.nicDma.contains x.cpu.external m

variable {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {b x y d : PlatformState} {k j h : Nat} {o r : StepObs}
  {t : BusCpu} {i : Fin 16}

namespace CpuDma

theorem bus (a : CpuDma e sig k x) (step : BusStep e (raiseSignal (sig k) x) t) :
    Frame c6iMetalLayout.nicDma.contains x.cpu.external t.external.ram := by
  obtain ⟨_,ret,fr⟩ := a
  rw [Option.some.inj (step.ram.symm.trans ret)]
  exact fr

theorem preservesTx (a : CpuDma e sig k x)
    (register : EgressRun.RegisterStep e sig k x y o)
    (events : ∀ u ∈ o.mmioWrites, u.offset = Reg.txSqDb) : Preserves e sig k x y o := by
  obtain ⟨m,ret,frame⟩ := a
  refine ⟨?_,⟨m,ret,frame.mono fun _ hp => region_dma hp⟩,register,?_,?_,?_⟩
  · intro u hu
    rw [events u hu]
    decide
  · intro u hu
    rw [events u hu]
    decide
  · intro u hu bad
    rw [events u hu] at bad
    exact False.elim ((by decide : Reg.txSqDb ≠ Reg.aqDb) bad)
  · intro _ n eq
    rw [Option.some.inj (eq.symm.trans ret)]
    exact frame.mono fun _ hp => aq_dma hp

theorem preserves (a : CpuDma e sig k x) (quiet : o.mmioWrites = [])
    (register : EgressRun.RegisterStep e sig k x y o) : Preserves e sig k x y o := by
  apply a.preservesTx register
  rw [quiet]
  intro _ mem
  contradiction

end CpuDma

end Kernel.Proofs.Direct.RunService
