import Kernel.Proofs.FamilyPathsReturn

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun (Regs)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {m n t : Ram} {rs : Regs} {x y : View} {r : Addr}

structure PathEffectF (m n : Ram) : Prop where
  effect : PathEffect m n
  filter : Frame (Window 0x62a9c0 22) m n

theorem PathEffectF.trans (a : PathEffectF m n) (b : PathEffectF n t) : PathEffectF m t :=
  ⟨a.effect.trans b.effect,a.filter.trans b.filter⟩

theorem PathEffectF.scratch (fr : Frame (fun p => Inputs p ∧ ¬ pathScratch p) m n) :
    PathEffectF m n := by
  refine ⟨.scratch fr,fr.mono ?_⟩
  intro p hp
  unfold Window at hp
  refine ⟨SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩),?_⟩
  unfold pathScratch Window
  omega

theorem PathEffectF.inputs (fr : Frame Inputs m n) : PathEffectF m n :=
  .scratch (fr.mono fun _ hp => hp.1)

structure PathResultF (rs : Regs) (m : Ram) (x : View) : Prop where
  result : PathResult rs m x
  filter : Frame (Window 0x62a9c0 22) m x.ram

theorem PathReturn.resultF (h : PathReturn rs r n x) (nb : r ≠ 0x4000000000000000)
    (ef : PathEffectF m n) : PathResultF rs m x :=
  ⟨h.result nb ef.effect,by rw [h.ram]; exact ef.filter⟩

theorem PathResultF.before (h : PathResultF rs n x) (ef : PathEffectF m n) :
    PathResultF rs m x :=
  ⟨h.result.before ef.effect,ef.filter.trans h.filter⟩

theorem PathResultF.actual (h : PathResultF rs m x) (mt : Matches x y) : PathResultF rs m y :=
  ⟨h.result.actual mt,h.filter.trans (PathEffectF.inputs mt.mem).filter⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths
