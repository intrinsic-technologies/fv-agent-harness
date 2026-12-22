import Kernel.Proofs.FamilyExecPreArgvStage
import Kernel.Proofs.AssemblyPhysicalLeaf

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k j n : Nat} {a c : PlatformState} {o : StepObs} {R : Resume.Post}

theorem slotPml4_high : ∀ s : Fin 16, 0x1c10000 ≤ (c6iMetalLayout.slotPml4 s).toNat := by
  decide +kernel

theorem workspace_not_dma {p : Addr} (hp : Workspace p) : ¬ Direct.HighCert.Dma p := by
  intro d
  unfold Direct.HighCert.Dma at d
  unfold SlotModel.Workspace at hp
  rcases hp with h | h | h
  · omega
  · omega
  · unfold SlotModel.Leaf at h
    obtain ⟨s,lo,_⟩ := h
    have := slotPml4_high s
    omega

variable [Kernel.Proofs.NetworkConfig]

theorem checkedQuiet {D : Addr → Prop} {J : Addr → UInt8 → Prop} {K : Addr → Prop}
    (away : ∀ p v, J p v → ¬ Direct.HighCert.Dma p)
    (h : KernelCode.Checked D J w e sig (TameCheck True K w e sig) k a c o) :
    RunService.QuietCpu e sig k a c o := by
  obtain ⟨trace,⟨⟨live,_⟩,_⟩⟩ := h
  exact ⟨trace.priv.1,live.1.quiet.2.2,trace.cpuDma away,trace.trace.registerStep⟩

theorem ExecTick.quiet (hw : valid w) (h : ExecTick w e sig k a c o) :
    RunService.QuietCpu e sig k a c o := by
  rcases h with s | s | s | s
  · exact RunService.QuietCpu.kernel s.request.kernel
  · obtain ⟨⟨chk,_⟩,_⟩ := s
    exact checkedQuiet (fun _ _ hp => hp.elim workspace_not_dma False.elim) chk
  · obtain ⟨⟨chk,_⟩,_⟩ := s
    exact checkedQuiet (fun _ _ f => f.elim) chk
  · rcases s with s | s
    · obtain ⟨⟨chk,_⟩,_⟩ := s
      exact checkedQuiet (fun _ _ f => f.elim) chk
    · exact (NetRun.DenialVisit.Leaf.checked (b := a) hw s).2.toQuietCpu

end Kernel.Proofs.Direct.SlotModel.HighCert
