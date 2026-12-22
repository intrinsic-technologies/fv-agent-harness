import Kernel.Proofs.ServiceNoFileFrame
import Kernel.Proofs.SysCallDup2Channels

namespace Kernel.Proofs.Direct.ServiceNoFile
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open SlotModel.FsRecovery.Close (Retains Survivors)
open FsRun (number RuntimeTables)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {m n : Ram} {w : InitialWorld}

theorem Safe.survivors (h : Safe m) (rt : RuntimeTables w n)
    (files : Survivors m n)
    (source : ∀ p d, number n p d ≠ 0 → ∃ f, number n p d = number m p f) :
    Safe n := by
  intro p small other d o idx
  have nz : number n p d ≠ 0 := by rw [idx]; exact Nat.succ_ne_zero _
  obtain ⟨f,prior⟩ := source p d nz
  have kind := (SlotModel.FsRun.Dup2.describe files rt nz).1
  rw [idx] at kind
  rw [← kind]
  exact h p small other f o (prior.symm.trans idx)

theorem Safe.retains (h : Safe m) (rt : RuntimeTables w n) (keep : Retains m n) :
    Safe n := by
  apply h.survivors rt keep.files
  intro p d nz
  exact ⟨d,congrArg UInt16.toNat (keep.slot p d nz).1⟩

end Kernel.Proofs.Direct.ServiceNoFile
