import Kernel.Proofs.NanoTimeAssemblyTicks
import Kernel.Proofs.KeyHandoffInteriorPlan

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.NanoTime.Sys (WithControl)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {i j k n t : Nat} {b c : PlatformState} {o : StepObs} {D : Addr → Prop}
  {J : Addr → UInt8 → Prop} {P X : Check} {H R : Resume.Post} {Q : View → Prop}

private theorem detourCarry (det : Resume.Detour e sig P i b j c) (start : H i b)
    (step : ∀ {k a d obs}, Edge e sig k a d obs → P k a d obs → H k a →
      X k a d obs ∧ H (k+1) d) :
    Resume.Detour e sig (fun k a d obs => P k a d obs ∧ X k a d obs) i b j c ∧ H j c := by
  cases det with
  | one edge chk =>
    obtain ⟨r,post⟩ := step edge chk start
    exact ⟨.one edge ⟨chk,r⟩,post⟩
  | two edge chk ret last =>
    obtain ⟨r,mid⟩ := step edge chk start
    obtain ⟨s,post⟩ := step ret last mid
    exact ⟨.two edge ⟨chk,r⟩ ret ⟨last,s⟩,post⟩

theorem costCarry (path : Resume.PlanCost e sig P n i b R) (start : H i b)
    (step : ∀ {k a d obs}, Edge e sig k a d obs → P k a d obs → H k a →
      X k a d obs ∧ H (k+1) d) :
    Resume.PlanCost e sig (fun k a d obs => P k a d obs ∧ X k a d obs) n i b
      (fun j c => R j c ∧ H j c) := by
  revert start
  induction path with
  | here result => exact fun h => .here ⟨result,h⟩
  | @segment A G Inv Next Done a i b R init normal pause rank down zero post =>
    intro pre
    let both : Resume.Assertion A := fun x k y => Inv x k y ∧ H k y
    refine .segment (G := G) (Inv := both) (Next := Next) (Done := Done)
      ⟨init,pre⟩ ?_ ?_ rank down zero ?_
    · rintro x k y ⟨h,cur⟩ more block
      obtain ⟨z,d,o,mv,edge,chk,fwd,carry⟩ := normal h more block
      obtain ⟨r,next⟩ := step edge chk cur
      exact ⟨z,d,o,mv,edge,⟨chk,r⟩,⟨fwd,next⟩,carry⟩
    · rintro x k y ⟨h,cur⟩ more go
      obtain ⟨l,d,det,fwd,spent⟩ := pause h more go
      obtain ⟨checked,next⟩ := detourCarry det cur step
      exact ⟨l,d,checked,⟨fwd,next⟩,spent⟩
    · exact fun done h => ⟨post done h.1,h.2⟩
  | bind _ _ ih next =>
    intro pre
    exact (ih pre).bind fun h => next h.1 h.2

theorem stage_target (p : Addr) (hp : bootScratch.contains p) : ¬ HighCert.Target p := by
  have range : 0x803000 ≤ p.toNat ∧ p.toNat < 0x804000 := hp
  rintro ((ws | dma) | high)
  · exact KeyHandoff.stage_separate p (.inl (.inr (.inr ws.input))) hp
  · unfold Direct.HighCert.Dma at dma
    omega
  · omega

variable [Kernel.Proofs.NetworkConfig]

theorem secure_stage (h : HighCert.KernelSecure D J w e sig k b c o) :
    Frame bootScratch.contains b.cpu.external c.cpu.external := by
  cases h.kernel with
  | issue wit =>
    obtain ⟨t,issued,served⟩ := wit.bus
    have pre := wit.ready.toReady.raise (sig k)
    rw [← (raised_fields (sig k) b).2.2.2.2.1]
    exact (issued.frame.mono fun p hp => stage_target p hp).trans
      (device_frame_on served.exactStep issued.uniform.1.ram pre.dma pre.bar
        fun p hp => (UserRun.stable_away pre.world (KeyHandoff.stage_stable 0 p hp)).2)
  | pause p => exact (KeyHandoff.kernel_checked (.inl p.slot)).2

theorem guard_service (h : HighCert.KernelSecure D J w e sig k b c o)
    (root : ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 b.cpu.CR3 = some v → v = 0) :
    KeyHandoff.GuardCheck e sig k b c o := by
  have cr3 : (raiseSignal (sig k) b).cpu.CR3 = b.cpu.CR3 := (Kept.raise b (sig k)).root
  refine ⟨⟨fun v act ne => ?_,fun v act ne => ?_⟩,secure_stage h⟩
  · rw [cr3] at act
    exact (ne (root v act)).elim
  · rw [cr3] at act
    exact (ne (root v act)).elim

end Kernel.Proofs.Direct.SlotModel.SysTransition
