import Kernel.Proofs.ConsoleRunStaging
import Kernel.Proofs.RoleLoaderValidateLoad
import Kernel.Proofs.ProcRecoveryValidatePublic

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RoleLoader
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def SharedRole (p : Addr) :=
  (Common p ∧ ¬ Window 0x222b00 4 p) ∨ Console.Staging p ∨
    Window 0x123ffd0 16 p ∨ Window 0x62a9c0 48 p

def AcrossRole (i : Fin 16) (p : Addr) :=
  SharedRole p ∨ (∃ j : Fin 16, j ≠ i ∧ Window (proc j).toNat 912 p) ∨
    Registry.outsideSlot i p

variable {w : InitialWorld} {r : Role} {x y z u : View} {i j : Fin 16} {p : Addr}
  {m n : Ram} {entry sp : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem AcrossRole.context (ne : j ≠ i) (h : ContextRegion j p) : AcrossRole i p := by
  refine .inr (.inl ⟨j,ne,?_⟩)
  unfold ContextRegion SavedRegion Window at h
  unfold Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem AcrossRole.brk (ne : j ≠ i) (h : UserAlloc.brkArea j p) : AcrossRole i p := by
  refine .inr (.inl ⟨j,ne,?_⟩)
  unfold UserAlloc.brkArea Window at h
  rw [proc_nat]
  unfold Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem AcrossRole.pages (ne : j ≠ i) (h : SlotInit.pages j p) : AcrossRole i p :=
  .inr (.inr (Registry.outside_pages ne h))

omit [Kernel.Proofs.NetworkConfig] in
theorem AcrossRole.range (h : AcrossRole i p) :
    p.toNat < 0x210b10 ∨ (0x222ae0 ≤ p.toNat ∧ p.toNat < 0x629300) ∨
    (0x62a9c0 ≤ p.toNat ∧ p.toNat < 0x1220000) ∨ 0x123ffd0 ≤ p.toNat := by
  rcases h with (⟨h,_⟩ | h | h) | ⟨j,_,h⟩ | h
  · unfold Common Area at h
    omega
  · have := Console.Staging.bounds h
    omega
  · unfold Window at h; omega
  · have := proc_nat j
    unfold Window at h
    omega
  · have := Registry.slot_bounds h.1
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem AcrossRole.other (h : AcrossRole i p) : ¬ Window (proc i).toNat 912 p := by
  have := proc_nat i
  unfold Window
  rcases h with (⟨h,_⟩ | h | h) | ⟨j,ne,h⟩ | h
  · unfold Common Area at h
    omega
  · have := Console.Staging.bounds h
    omega
  · unfold Window at h
    omega
  · have := proc_nat j
    have diff : j.val ≠ i.val := fun eq => ne (Fin.ext eq)
    unfold Window at h
    omega
  · have := Registry.slot_bounds h.1
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem AcrossRole.high (h : AcrossRole i p) :
    ¬ UserMap.leaves i p ∧ ¬ (c6iMetalLayout.slotRange i).contains p := by
  have low : p.toNat < 0x1a00000 ∨ Registry.outsideSlot i p := by
    rcases h with (⟨h,_⟩ | h | h) | ⟨j,_,h⟩ | h
    · left; unfold Common Area at h; omega
    · left; have := Console.Staging.bounds h; omega
    · left; unfold Window at h; omega
    · left; have := proc_nat j; unfold Window at h; omega
    · exact .inr h
  rcases low with lo | outside
  · constructor
    · have := (SlotInit.bounds i 3 (by decide)).1
      unfold UserMap.leaves Window
      omega
    · intro hit
      have := UserState.slot_high (s := i) hit
      omega
  · exact outside.2

omit [Kernel.Proofs.NetworkConfig] in
theorem AcrossRole.init (h : AcrossRole r.slot p) : ValidateKeep r p := by
  refine ⟨⟨h.other,?_,?_⟩,?_⟩
  · have := h.range
    unfold Window
    omega
  · rcases h with (⟨h,_⟩ | h | h) | ⟨j,_,h⟩ | h
    · exact (init_common r h).2.2
    · have := Console.Staging.bounds h; unfold Window; omega
    · unfold Window at h ⊢; omega
    · have := proc_nat j; unfold Window at h ⊢; omega
    · have := Registry.slot_bounds h.1; unfold Window; omega
  · rcases h with (⟨_,h⟩ | h | h) | ⟨j,_,h⟩ | h
    · exact h
    · have := Console.Staging.bounds h; unfold Window; omega
    · unfold Window at h ⊢; omega
    · have := proc_nat j; unfold Window at h ⊢; omega
    · have := Registry.slot_bounds h.1; unfold Window; omega

omit [Kernel.Proofs.NetworkConfig] in
theorem AcrossRole.check (h : AcrossRole i p) : CheckKeep p := by
  have := h.range
  exact check_outside (by omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem AcrossRole.args (h : AcrossRole i p) : ExecKeep p := by
  have := h.range
  unfold ExecKeep ArgCopyKeep Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem AcrossRole.count (h : AcrossRole i p) : ¬ Window (UserMap.countAddr i).toNat 8 p := by
  have hit := h.other
  rw [proc_nat] at hit
  rw [UserMap.count_nat]
  unfold Window at hit ⊢
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem AcrossRole.unmap (h : AcrossRole i p) : OutsideUnmap i 0x123fef0 p := by
  refine ⟨?_,h.high.1,h.count⟩
  have := h.range
  simp only [Window,BitVec.reduceToNat]
  omega

structure RetainedElf (w : InitialWorld) (r : Role) (x u : View) : Prop
    extends LoadingElf w r x u where
  frame : Frame (AcrossRole r.slot) x.ram u.ram

theorem retained_elf (c : Validating w r x y) (ok : Validated w r y z)
    (d : RoleData w (r.slot.val+1) z.ram) (h : LoadReady w r z u) : RetainedElf w r x u := by
  obtain ⟨_,setup,call⟩ := h.calls
  refine ⟨loading_elf c ok d h,?_⟩
  exact (((c.frame.mono fun _ hp => AcrossRole.init hp).trans
    (ok.frame.mono fun _ hp => AcrossRole.check hp)).trans
    (setup.frame.mono fun _ hp => AcrossRole.args hp)).trans
    (call.frame.mono fun _ hp => AcrossRole.unmap hp)

end Kernel.Proofs.Direct.RoleLoader
