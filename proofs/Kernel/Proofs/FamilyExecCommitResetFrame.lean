import Kernel.Proofs.FamilyExecCommitResetCall

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Direct.RoleLoader (proc proc_nat tf_nat ContextRegion SavedRegion)
open Direct.FsRun (TableBytes)
open Direct.UserAlloc (brkArea)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {i v : Fin 16} {p : Addr} {m r : Ram}

def ExecResetBase (p : Addr) : Prop :=
  Window 0x20d000 0x1f8 p ∨
  (∃ v : Fin 16, Window (0x20d210 + 912*v.val + 688) 28 p ∨
    Window (0x20d210 + 912*v.val + 724) 4 p) ∨
  RunService.DriverWord p ∨ TableBytes p ∨ BootPT.area p

def ExecResetKeep (i : Fin 16) (p : Addr) : Prop :=
  ExecResetBase p ∨ Window 0x20d1f8 4 p ∨
  (∃ v : Fin 16, v ≠ i ∧ Window (0x20d210 + 912*v.val) 760 p) ∨
  Window 0x123fe60 0xf0 p ∨ ∃ v : Fin 16, brkArea v p

theorem ExecResetBase.input (hp : ExecResetBase p) : Inputs p := by
  rcases hp with h | ⟨v,h⟩ | h | h | h
  · exact ExecHeader.input (.inl (by unfold Window at h ⊢; omega))
  · exact ExecHeader.input (.inr (.inl ⟨v,by unfold Window at h ⊢; omega⟩))
  · exact ExecHeader.input (.inr (.inr h))
  · exact h.records.input
  · exact Direct.Inputs.tables h

theorem ExecResetKeep.input (hp : ExecResetKeep i p) : Inputs p := by
  rcases hp with h | h | ⟨v,_,h⟩ | h | ⟨v,h⟩
  · exact h.input
  · exact ExecHeader.input (.inl (by unfold Window at h ⊢; omega))
  · exact ExecHeader.input (.inr (.inl ⟨v,h⟩))
  · exact .inl (.inr (.inl (by unfold Window at h; omega)))
  · exact ExecHeader.input (.resource (.inr ⟨v,.inr (.inr h)⟩))

theorem ExecResetBase.outside (hp : ExecResetBase p) (i : Fin 16) :
    ¬ ContextRegion i p := by
  unfold ContextRegion SavedRegion Window
  rw [proc_nat]
  rcases hp with h | ⟨v,h⟩ | h | h | h
  · unfold Window at h; omega
  · unfold Window at h; omega
  · have := h.range; omega
  · rcases h with (h | h) | ⟨j,h⟩ | ⟨j,h⟩ | ⟨j,h⟩
    all_goals first | omega | (unfold Window at h; omega)
  · unfold BootPT.area at h; omega

theorem ExecResetKeep.outside (hp : ExecResetKeep i p) : ¬ ContextRegion i p := by
  rcases hp with h | h | ⟨v,ne,h⟩ | h | ⟨v,h⟩
  · exact h.outside i
  all_goals unfold ContextRegion SavedRegion Window; rw [proc_nat]
  · unfold Window at h; omega
  · have apart : v.val ≠ i.val := fun eq => ne (Fin.ext eq)
    unfold Window at h; omega
  · unfold Window at h; omega
  · unfold brkArea Window at h; omega

theorem ExecResetKeep.stack (hp : ExecResetKeep i p) : ¬ Window 0x123fe40 16 p := by
  unfold Window
  rcases hp with (h | ⟨v,h⟩ | h | h | h) | h | ⟨v,_,h⟩ | h | ⟨v,h⟩
  · unfold Window at h; omega
  · unfold Window at h; omega
  · have := h.range; omega
  · have := h.records.2; omega
  · unfold BootPT.area at h; omega
  · unfold Window at h; omega
  · unfold Window at h; omega
  · unfold Window at h; omega
  · unfold brkArea Window at h; omega

theorem ExecResetKeep.fill (hp : ExecResetKeep i p) :
    Direct.Fill.outside 0x123fe40 (RoleLoader.tf i) 176 p := by
  have miss := hp.outside
  have stack := hp.stack
  refine ⟨fun hit => miss (.inl (.inl ?_)),?_⟩
  · rw [← tf_nat]; exact hit
  · simp only [BitVec.reduceToNat]
    unfold Window at stack ⊢
    omega

theorem execResetPush (i : Fin 16) (m : Ram) (ret : Addr) :
    Frame (ExecResetKeep i) m (memStore m 0x123fe48 ret) := by
  refine Frame.afterWrite _ _ _ (.refl _) (by decide) ?_
  intro q hp lo hi
  simp only [BitVec.reduceToNat] at lo hi
  exact hp.stack (by unfold Window; omega)

theorem execResetBreak (h : Frame (ExecResetKeep i) m r) (v : Fin 16) :
    Frame (brkArea v) m r :=
  h.mono fun _ hp => .inr (.inr (.inr (.inr ⟨v,hp⟩)))

theorem execResetSaved : Inside (ExecResetKeep i) 0x123fe60 8 := by
  refine ⟨by decide,by decide,?_⟩
  intro q lo hi
  simp only [BitVec.reduceToNat] at lo hi
  exact .inr (.inr (.inr (.inl (by unfold Window; omega))))

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
