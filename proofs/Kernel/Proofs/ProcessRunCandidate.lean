import Kernel.Proofs.ProcessRunEarly
import Kernel.Proofs.ProcessRunOwner

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {p c : Fin 16} {x y : View} {m : Ram} {rs : Regs}
variable {s : TraceStates} {j : Nat}

theorem ForkAtTarget.prepare (h : ForkAtTarget rs m p x)
    (ip : x.pc = 0x201455) (idx : x.regs[14] = bump c.val)
    (pre : InheritSource m p c) (res : ForkResources p m) (valid : FxState.ValidSlot m p) :
    Cert (10 + (if ownsFp x.ram p then 2 else 0)) x
      (fun y => PendingCopy rs p c y ∧ Frame awayCall x.ram y.ram) := by
  have f : Frame (sourceArea p) m x.ram := by rw [h.ram]; exact source_stack _ _ _
  have fx : FxState.ValidSlot x.ram p := by
    rw [h.ram]
    apply valid.frame
    refine (fork_stack_frame rs m).mono ?_
    intro q hq
    have := FxState.Save.region_bounds p hq
    unfold Window
    omega
  exact (fork_fp_choice h ip idx).bind fun _ choice =>
    choice.prepare_frame (pre.frame (source_roles f)) (res.frame f) (fun _ => fx)

theorem ForkAtTarget.choose (h : ForkAtTarget rs (s j).cpu.external p x)
    (roles : Roles s j) (live : Transport.live lm (s j) p)
    (can : memLoad (s j).cpu.external (fieldAddr p 712) 32 ≠ 0)
    (res : ForkResources p (s j).cpu.external) (valid : FxState.ValidSlot (s j).cpu.external p) :
    x.pc = 0x2015cb ∨ ∃ c : Fin 16, p ≠ c ∧ 3 ≤ c.val ∧
      memLoad (s j).cpu.external (fieldAddr c 688) 32 = 0 ∧
      Cert (10 + (if ownsFp x.ram p then 2 else 0)) x
        (fun y => PendingCopy rs p c y ∧ Frame awayCall x.ram y.ram) := by
  rcases h.choice with exhausted | ⟨ip,c,big,idx,free⟩
  · exact .inl exhausted
  have pre := InheritSource.of_roles roles live can big free
  exact .inr ⟨c,pre.diff,big,free,h.prepare ip idx pre res valid⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun
