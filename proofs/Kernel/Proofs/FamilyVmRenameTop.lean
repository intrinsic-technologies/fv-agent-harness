import Kernel.Proofs.FamilyVmRenameRoute

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Rename
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World
open Kernel.Proofs.Direct.ProcessRun (Regs entryAddr fieldAddr field_nat)
open Kernel.Proofs.Direct.FsRun (RuntimeTables)
open Kernel.Proofs.Registry.PC
open Direct.LoaderBoundary (AvoidCert)
open Paths (PathEffect PathEffectF PathResultF callerUid)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {i : Fin 16} {rs : Regs} {m : Ram} {z : View}

theorem Resolved.effect (h : Resolved i rs m z) : PathEffectF m z.ram :=
  PathEffectF.scratch h.frame

theorem Resolved.uid (h : Resolved i rs m z) (uid : callerUid i m ≠ 0) :
    callerUid i z.ram ≠ 0 := by
  have role : Inside (fun p => Inputs p ∧ RunGuardCold.Fresh.BodyKeep p) (fieldAddr i 700) 4 := by
    unfold Inside
    rw [field_nat i (by decide)]
    refine ⟨by omega,by omega,?_⟩
    intro p lo hi
    exact ⟨Workspace.input (.inl ⟨by omega,by omega⟩),.inl (by omega)⟩
  unfold callerUid
  rw [h.effect.effect.keep.load (n := 32) role]
  exact uid

theorem Resolved.route (h : Resolved i rs m z) (rt : RuntimeTables w m)
    (uid : callerUid i m ≠ 0) : ∃ cost, PhysicalJournal.Cert cost z (PathResultF rs m) := by
  have live : Live rs m z := ⟨h.sp,h.bp,h.saved,h.ret,h.effect⟩
  by_cases ok : z.regs[0] = 0
  · obtain ⟨c,run⟩ := checksStage (rs := rs) (m := m) z.ram h.old (h.success ok)
      (h.effect.effect.tables rt) (h.uid uid)
    refine ⟨2+c,(newTest h.pc).bind ?_⟩
    rintro y ⟨ypc,regs,ram⟩
    exact run y (live.keep (by rw [regs]) (by rw [regs]) ram) ram (by rw [ypc,ite_eq_left ok])
      (by rw [regs]; exact h.bx) (by rw [regs]; exact h.r12) (by rw [regs]; exact h.r15)
  refine ⟨2+7,(newTest h.pc).bind ?_⟩
  rintro y ⟨ypc,regs,ram⟩
  exact (live.keep (by rw [regs]) (by rw [regs]) ram).exit (by rw [ypc,ite_eq_right ok])
    (by rw [regs]; exact h.nonblocking)

end Kernel.Proofs.Direct.SlotModel.FsRun.Rename
