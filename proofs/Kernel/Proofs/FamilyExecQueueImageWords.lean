import Kernel.Proofs.FamilyExecCommitImage
import Kernel.Proofs.EgressRunPassive

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution
set_option autoImplicit false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {i : Fin 16} {l : Nat}

theorem AtImageCall.queueFrame (h : AtImageCall w e sig b i a l c) :
    Frame (fun p => Window 0x62a9c0 22 p ∨ RunService.CounterBytes p ∨ EgressRun.TxIndices p)
      a.cpu.external c.cpu.external := by
  obtain ⟨y,z,t,call,out,img,mt⟩ := h.route
  have push (m : Ram) (ret : Addr) :
      Frame (Window 0x62a9c0 44) m (memStore m 0x123fe98 ret) := by
    refine Frame.afterWrite _ _ _ (.refl _) (by decide) ?_
    intro p hp lo _
    unfold Window at hp
    simp only [BitVec.reduceToNat] at lo
    omega
  have first : Frame (Window 0x62a9c0 44) (view a).ram y.ram := by
    rw [call.ram]
    exact push _ _
  have sweep : Frame (Window 0x62a9c0 44) y.ram z.ram := by
    apply (out.effect.frame execSweepRoom).mono
    intro p hp
    unfold Window at hp
    refine ⟨.inl ?_,.inr (by omega),fun _ => .inr (by omega),.inr (by omega),
      fun _ => .inr (by omega)⟩
    simp only [BitVec.reduceToNat]
    omega
  have last : Frame (Window 0x62a9c0 44) z.ram t.ram := by
    rw [img.ram]
    exact push _ _
  intro p hp
  unfold RunService.CounterBytes EgressRun.TxIndices Window at hp
  have within : Window 0x62a9c0 44 p := by unfold Window; omega
  have input : Inputs p := .inl (.inl ⟨by omega,by omega⟩)
  exact (mt.mem p input).trans (((first.trans sweep).trans last) p within)

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
