import Kernel.Proofs.UserCopyBoundary
import Kernel.Proofs.UserCopyBoundedScheduled

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Bounded.HighCert
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution
open Direct.HighCert (Policy)
open Kernel.Proofs.Direct.CopyGuard (Spill Run Logged nmi)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i n : Nat}
variable {b : PlatformState} {x : View}
variable {D P : Addr → Prop} {J : Addr → UInt8 → Prop} {Q : View → Prop} {I : Resume.Post}

theorem Track.run (proof : Track (Spill x.regs[4]) D J n x Q)
    (handler : KernelHandler w e sig) (ready : SlotModel.HighCert.Ready w e b)
    (state : KernelState b) (same : Direct.HighCert.Matches D x (view b))
    (fr : Frame (Resume.StableByte w) x.ram b.cpu.external)
    (policy : Policy e sig (SlotModel.HighCert.Trace D J w e sig) D I) (inv : I i b)
    (record : ∀ p v, J p v → P p)
    (popped : ∀ z, Q z → z.regs[4].toNat = x.regs[4].toNat + 8) : Run e sig i b P := by
  have plan := proof.followWith handler ready state same fr policy inv
  have sp : regRsp b.cpu = x.regs[4] := by
    change (view b).regs[4] = _
    rw [same.regs]
  have path : Resume.PlanCost e sig (Logged e sig b P) n i b
      (fun _ c => (regRsp c.cpu).toNat = (regRsp b.cpu).toNat + 8) := by
    refine (plan.map (Q := Logged e sig b P) ?_).weaken ?_
    · intro k a c o _ tick p v hit
      rcases tick.2 p v hit with stack | ist | log
      · exact .inl (.inl (sp.symm ▸ stack))
      · exact .inl (.inr (nmi ist))
      · exact .inr (record p v log)
    · rintro _ c ⟨_,_,_,_,_,_,y,out,mt,_⟩
      rw [sp]
      change (view c).regs[4].toNat = _
      rw [mt.regs]
      exact popped y out
  intro t le
  rcases path.until le with ⟨j,c,span,_,bound,out⟩ | partialRun
  · exact .inl ⟨j,c,span,bound,out⟩
  · exact .inr partialRun

end Kernel.Proofs.Direct.SlotModel.Bounded.HighCert
