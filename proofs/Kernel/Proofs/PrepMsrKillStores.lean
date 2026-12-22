import Kernel.Proofs.PrepMsrKillFamily
import Kernel.Proofs.ProcessRunStores

namespace Kernel.Proofs.Direct.SlotModel.Kill
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {m n : Ram} {b c : PlatformState} {i t : Fin 16} {off size : Nat}
  {v : BitVec size}

theorem Family.retain (f : Family m) (counter : nextPid n = nextPid m)
    (survivors : ∀ t, stateWord n t ≠ 0 →
      stateWord m t ≠ 0 ∧ pidWord n t = pidWord m t ∧
      (parentWord n t = 0 ∨ parentWord n t = parentWord m t) ∧
      (stateWord n t = stateWord m t ∨ stateWord n t = 1 ∨
        stateWord n t = 2 ∨ stateWord n t = 3)) : Family n := by
  constructor
  ·
    intro t used
    obtain ⟨old,idEq,parent,state⟩ := survivors t used
    obtain ⟨valid,age,less⟩ := f t old
    rw [idEq,counter]
    refine ⟨state.elim (fun eq => eq.symm ▸ valid) id,?_,less⟩
    rcases parent with zero | same
    · rw [zero]
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) age
    · rw [same]
      exact age
  · exact f.unique.retain fun v used =>
      ⟨(survivors v used).1,(survivors v used).2.1⟩

theorem fieldEq (h : FieldEq b c t off) (fit : off + 4 ≤ 912) :
    memLoad c.cpu.external (fieldAddr t off) 32 =
      memLoad b.cpu.external (fieldAddr t off) 32 :=
  (field_load c t fit).trans ((congrArg UInt32.toBitVec h).trans (field_load b t fit).symm)

theorem Family.store (f : Family b.cpu.external) (w : ProcStore b c i off v)
    (fit : off + size/8 ≤ 912) (counter : Frame (Window 0x20d1f4 4) b.cpu.external c.cpu.external)
    (same : stateWord c.cpu.external i ≠ 0 →
      stateWord b.cpu.external i ≠ 0 ∧ pidWord c.cpu.external i = pidWord b.cpu.external i ∧
      (parentWord c.cpu.external i = 0 ∨ parentWord c.cpu.external i = parentWord b.cpu.external i) ∧
      (stateWord c.cpu.external i = stateWord b.cpu.external i ∨ stateWord c.cpu.external i = 1 ∨
        stateWord c.cpu.external i = 2 ∨ stateWord c.cpu.external i = 3)) :
    Family c.cpu.external := by
  apply f.retain (counter_eq counter)
  intro t used
  by_cases eq : i = t
  · subst t
    exact same used
  have st : stateWord c.cpu.external t = stateWord b.cpu.external t :=
    fieldEq (w.apart fit (by decide) (by decide) (.inl eq)) (by decide)
  exact ⟨fun zero => used (st.trans zero),
    fieldEq (w.apart fit (by decide) (by decide) (.inl eq)) (by decide),
    .inr (fieldEq (w.apart fit (by decide) (by decide) (.inl eq)) (by decide)),.inl st⟩

theorem storeEvent (mem : Frame Inputs
    (memStore b.cpu.external (fieldAddr i off) v) c.cpu.external) (fit : off + size/8 ≤ 912) :
    ProcStore b c i off v ∧ Frame (Window 0x20d1f4 4) b.cpu.external c.cpu.external := by
  refine ⟨mem.mono fun _ hp => .inl (role_workspace hp),?_⟩
  have atField := field_nat i (off := off) (by omega)
  refine Frame.trans (m' := memStore b.cpu.external (fieldAddr i off) v)
    (Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_) (mem.mono ?_)
  · intro q h lo hi
    unfold Window at h
    omega
  · intro q h
    exact Workspace.input (SlotModel.LoaderBoundary.nextPid.2.2 q h.1 h.2)

theorem Family.orphan (f : Family b.cpu.external)
    (mem : Frame Inputs (memStore b.cpu.external (fieldAddr i 696) 0#32) c.cpu.external) :
    Family c.cpu.external := by
  obtain ⟨w,counter⟩ := storeEvent mem (by decide)
  apply f.store w (by decide) counter
  intro used
  have st : stateWord c.cpu.external i = stateWord b.cpu.external i :=
    fieldEq (w.apart (by decide) (by decide) (by decide) (.inr (.inr (by decide)))) (by decide)
  have pp : parentWord c.cpu.external i = 0 :=
    (field_load c i (off := 696) (by decide)).trans
      (congrArg UInt32.toBitVec (ProcStore.dword (d := 0) w (by decide) (by decide)))
  exact ⟨fun zero => used (st.trans zero),
    fieldEq (w.apart (by decide) (by decide) (by decide) (.inr (.inr (by decide)))) (by decide),
    .inl pp,.inl st⟩

theorem Family.zombie (f : Family b.cpu.external)
    (mem : Frame Inputs (memStore b.cpu.external (fieldAddr i 688) 3#32) c.cpu.external)
    (occupied : stateWord b.cpu.external i ≠ 0) :
    Family c.cpu.external := by
  obtain ⟨w,counter⟩ := storeEvent mem (by decide)
  apply f.store w (by decide) counter
  intro _
  have st : stateWord c.cpu.external i = 3 :=
    (field_load c i (off := 688) (by decide)).trans
      (congrArg UInt32.toBitVec (ProcStore.dword (d := 3) w (by decide) (by decide)))
  exact ⟨occupied,
    fieldEq (w.apart (by decide) (by decide) (by decide) (.inr (.inl (by decide)))) (by decide),
    .inr (fieldEq (w.apart (by decide) (by decide) (by decide) (.inr (.inl (by decide))))
      (by decide)),.inr (.inr (.inr st))⟩

theorem Family.release (f : Family b.cpu.external)
    (mem : Frame Inputs (memStore b.cpu.external (fieldAddr i 688) 0#64) c.cpu.external) :
    Family c.cpu.external := by
  obtain ⟨w,counter⟩ := storeEvent mem (by decide)
  apply f.store w (by decide) counter
  intro used
  exact (used ((field_load c i (off := 688) (by decide)).trans
    (congrArg UInt32.toBitVec (RoleStep.release w).2))).elim

end Kernel.Proofs.Direct.SlotModel.Kill
