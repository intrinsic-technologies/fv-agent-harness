import Kernel.Proofs.FamilyExecCommitSegmentPlan
import Kernel.Proofs.FamilyVmUnmapQueueKeep

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.Schedule (carry_prior)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

abbrev LiveBytes (p : Addr) : Prop :=
  Window 0x62a9c0 22 p ∨ RunService.CounterBytes p ∨ EgressRun.TxIndices p

theorem LiveBytes.input {p : Addr} (hp : LiveBytes p) : Inputs p := by
  rcases hp with h | h | h
  · exact (Direct.NetRun.DenialVisit.Memory.filterKeepB (s := 0) h).2.2.2
  · exact (Direct.NetRun.DenialVisit.Memory.counterKeepB (s := 0) h).2.2.2
  · exact (Direct.NetRun.DenialVisit.Memory.txKeepB (s := 0) h).2.2.2

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b d : PlatformState} {j t : Nat} {m : Ram}

variable [Kernel.Proofs.NetworkConfig]

theorem ExecRestoring.segmentPlanQ (v : ExecRestoring w e sig b i j a m t d)
    (hb : Booted pin w e b) (call : ExecSegCall i (view d)) :
    Resume.PlanCost e sig (ExecSegmentTick w e sig) 15 t d (fun l f =>
      ExecSegmented w e sig b i j a m l f ∧ Frame LiveBytes d.cpu.external f.cpu.external) := by
  have plan := execSegments (k := t) (sig := sig) hb.2.1 v.selected call
  apply (carry_prior plan.history v.conditions.prior).weaken
  rintro l f ⟨⟨path,_,out⟩,prior⟩
  have next := v.toExecKernelVisit.segmentAdvance hb path out prior
  have ctx := v.context.frame (out.frame.mono fun _ hp => execContextInput hp)
  have own : Schedule.owner f.cpu.external = 0xffffffff :=
    (out.frame.load (a := 0x20d1f8) (n := 32) (by direct_bounds)).trans v.unowned
  exact ⟨⟨⟨next,ctx,own,v.frame.trans (out.frame.mono fun _ hp => hp.input)⟩,
    out.pc,out.regs,out.info,out.fs,out.gs⟩,out.frame.mono fun _ hp => LiveBytes.input hp⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
