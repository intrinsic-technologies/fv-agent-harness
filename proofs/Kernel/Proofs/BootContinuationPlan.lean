import Kernel.Proofs.BootContinuationHighTrace
import Kernel.Proofs.LoaderBoundaryTracked
import Kernel.Proofs.HighCertSecure

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {i j n : Nat} {b c : PlatformState} {P : Check} {H R : Resume.Post}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop}

namespace BootPair

private theorem detourPaired (det : Resume.Detour e sig P i b j c) (start : H i b)
    (step : ∀ {k a d obs}, Edge e sig k a d obs → P k a d obs → H k a →
      ModelReplay w e sig k a ∧ H (k+1) d) :
    Resume.Detour e sig (Paired w e sig P) i b j c ∧ H j c := by
  cases det with
  | one edge chk =>
    obtain ⟨r,post⟩ := step edge chk start
    exact ⟨.one edge ⟨chk,r⟩,post⟩
  | two edge chk ret last =>
    obtain ⟨r,mid⟩ := step edge chk start
    obtain ⟨s,post⟩ := step ret last mid
    exact ⟨.two edge ⟨chk,r⟩ ret ⟨last,s⟩,post⟩

theorem costPairedWith (path : Resume.PlanCost e sig P n i b R) (start : H i b)
    (step : ∀ {k a d obs}, Edge e sig k a d obs → P k a d obs → H k a →
      ModelReplay w e sig k a ∧ H (k+1) d) :
    Resume.PlanCost e sig (Paired w e sig P) n i b (fun j c => R j c ∧ H j c) := by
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
      obtain ⟨checked,next⟩ := detourPaired det cur step
      exact ⟨l,d,checked,⟨fwd,next⟩,spent⟩
    · exact fun done h => ⟨post done h.1,h.2⟩
  | bind _ _ ih next =>
    intro pre
    exact (ih pre).bind fun h => next h.1 h.2

theorem costPaired (path : Resume.PlanCost e sig P n i b R) (hm : restricted w b.cpu.external)
    (step : ∀ {k a d obs}, P k a d obs → restricted w a.cpu.external →
      ModelReplay w e sig k a ∧ restricted w d.cpu.external) :
    Resume.PlanCost e sig (Paired w e sig P) n i b
      (fun j c => R j c ∧ restricted w c.cpu.external) :=
  costPairedWith (H := fun _ y => restricted w y.cpu.external) path hm
    (fun _ h => step h)

theorem planPairedWith (path : Resume.Plan e sig P i b R) (start : H i b)
    (step : ∀ {k a d obs}, Edge e sig k a d obs → P k a d obs → H k a →
      ModelReplay w e sig k a ∧ H (k+1) d) :
    Resume.Plan e sig (Paired w e sig P) i b (fun j c => R j c ∧ H j c) := by
  revert start
  induction path with
  | here result => exact fun h => .here ⟨result,h⟩
  | @segment A G Inv Next Done a i b R init normal pause rank down post =>
    intro pre
    let both : Resume.Assertion A := fun x k y => Inv x k y ∧ H k y
    refine .segment (G := G) (Inv := both) (Next := Next) (Done := Done)
      ⟨init,pre⟩ ?_ ?_ rank down ?_
    · rintro x k y ⟨h,cur⟩ more block
      obtain ⟨z,d,o,mv,edge,chk,fwd,carry⟩ := normal h more block
      obtain ⟨r,next⟩ := step edge chk cur
      exact ⟨z,d,o,mv,edge,⟨chk,r⟩,⟨fwd,next⟩,carry⟩
    · rintro x k y ⟨h,cur⟩ more go
      obtain ⟨l,d,det,fwd,spent⟩ := pause h more go
      obtain ⟨checked,next⟩ := detourPaired det cur step
      exact ⟨l,d,checked,⟨fwd,next⟩,spent⟩
    · exact fun done h => ⟨post done h.1,h.2⟩
  | bind _ _ ih next =>
    intro pre
    exact (ih pre).bind fun h => next h.1 h.2

end BootPair

end Kernel.Proofs.Direct
