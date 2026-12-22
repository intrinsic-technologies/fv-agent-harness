import Kernel.Proofs.NetRunFirst
import Kernel.Proofs.RunServiceGuard

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b x y : PlatformState}
  {j k : Nat} {o : StepObs}

def TxMiss (p : Addr) : Prop :=
  NetRun.BudgetBytes p ∨ Window 0x62a9e0 2 p ∨
    (enaTxSqBase ≤ p.toNat ∧ p.toNat < enaTxSqBase + enaRingPageSize) ∨
    (enaRxSqBase ≤ p.toNat ∧ p.toNat < enaRxSqBase + enaRingPageSize)

theorem flagSame (s : RunService.GuardedCpu w e sig k x y o) (edge : Edge e sig k x y o)
    (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma) :
    ramReadU32 y.cpu.external KernelLinkMap.pinned.nicOnlineFlag =
      ramReadU32 x.cpu.external KernelLinkMap.pinned.nicOnlineFlag := by
  obtain ⟨t,step,rfl,_⟩ := retired_iff.mp edge
  have cfg : (raiseSignal (sig k) x).nic.cfg.dma = c6iMetalLayout.nicDma := by
    rw [(raised_fields _ _).1,dma]
  obtain ⟨m,ret,fr⟩ := RunService.cpu_frame (D := fun p => ∃ u, p = MacLog.flagAddr u) s.log (by
    rintro _ v mem ⟨u,rfl⟩
    exact s.skip u v mem)
  refine (DmaRun.online_flag cfg e t).trans ?_
  rw [Option.some.inj (step.ram.symm.trans ret)]
  exact MacLog.flag_frame fun u => fr _ ⟨u,rfl⟩

end Kernel.Proofs.Direct.SlotModel.NetRow
