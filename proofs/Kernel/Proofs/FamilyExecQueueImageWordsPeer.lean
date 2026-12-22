import Kernel.Proofs.FamilyExecCommitImage
import Kernel.Proofs.ProcessRunTail

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution
open Direct.FsRun (Records TableBytes)
open SlotModel.FsRecovery.Close (OutsideTable fixed_low)
set_option autoImplicit false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {i : Fin 16} {l : Nat}

theorem AtImageCall.peerFds (h : AtImageCall w e sig b i a l c) (v : Fin 16) (ne : v ≠ i) :
    Frame (fdBytes v) a.cpu.external c.cpu.external := by
  obtain ⟨y,z,t,call,out,img,mt⟩ := h.route
  have first : Frame Records (view a).ram y.ram := by
    rw [call.ram]
    exact execCallFrame _ _
  have sweep : Frame (fdBytes v) y.ram z.ram := by
    apply (out.effect.frame execSweepRoom).mono
    intro p hp
    have distinct : v.val ≠ i.val := fun eq => ne (Fin.ext eq)
    unfold fdBytes Window at hp
    apply fixed_low execSweepRoom
    · unfold OutsideTable
      by_cases lt : i.val ≤ v.val <;> omega
    · omega
  have last : Frame Records z.ram t.ram := by
    rw [img.ram]
    exact execCallFrame _ _
  intro p hp
  have record : Records p := TableBytes.records (.inr (.inl ⟨v,hp⟩))
  exact (mt.mem p record.input).trans ((last p record).trans ((sweep p hp).trans (first p record)))

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
