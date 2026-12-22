import Kernel.Proofs.UserAccessRequest

namespace Kernel.Proofs.Direct.UserAccess
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable [inst : Bindings] {n : Nat} {s : BusCpu} {i : Fin 16} {seg : Segment} {off a : Addr}

private theorem probe (h : UserState.Hardware inst i s) (w : Width n)
    (hs : SegmentOK seg off a) (align : Memory_Alignment_Type) :
    (Check_Logical_Address_Is_Writable seg off n align).run s =
    (request seg off n align .Memory_Write true (fun _ => pure ())).run s := by
  have ht : Walk.Machine inst (afterFetches s 1) := h.machine.transfer rfl
  have pos : 0 < (logical s seg off n).num_bytes := by
    change (0 : Int) < (↑(n/8 : Nat) : Int)
    have := w.bounds
    omega
  have lin := linear ht h.flat (logical s seg off n) a hs pos align false
  unfold Check_Logical_Address_Is_Writable request
  rw [specM_bind_run _ _ (checkWritePermission_run_of_mode s seg
    (in64BitMode_of_flatCode64 h.flat h.machine.lma))]
  have getEq : (get : Walk.Action BusCpu).run (afterFetches s 1) =
      (.ok (afterFetches s 1),afterFetches s 1) := rfl
  rw [specM_bind_run _ _ (create s seg off w),specM_bind_run _ _ getEq,
    specM_bind_run _ _ (create s seg off w),specM_bind_run _ _ getEq]
  rcases linearCases (logical s seg off n) a align with ⟨_,_,eq⟩ | eq <;> rw [eq] at lin
  · rw [specM_bind_run_error _ _ lin,specM_bind_run_error _ _ lin]
  · rw [specM_bind_run _ _ lin,specM_bind_run _ _ lin,specM_bind_run _ _ (divide n _)]
    let rest : Walk.Action Unit := do
      let _ ← Translate_Linear_To_Physical.interpreted (linearize (logical s seg off n) a) .Memory_Write
      pure ()
    exact (specM_bind_run _ (fun _ => rest)
      (debugCheck_run true a (↑(n/8 : Nat)) (afterFetches s 1) h.debug)).symm

theorem writable (h : UserState.Hardware inst i s) (holes : Holes s.external.ram)
    (backed : UserRun.SlotBacked s.external.ram i) (hs : SegmentOK seg off a)
    (w : Width n) (align : Memory_Alignment_Type) :
    ∃ r : Except Fault Unit, (∀ e, r = .error e → DataFault e) ∧ ∀ z, UserInstr.Prefix.Variant i s z →
      (Check_Logical_Address_Is_Writable seg off n align).run z = (r,afterFetches z 1) := by
  rcases prepare h holes backed hs w align .Memory_Write true (fun _ => pure ())
    with ⟨e,err,fail⟩ | ⟨_,_,_,run⟩
  · refine ⟨.error e,?_,fun z hz => (probe (variantHardware h hz) w hs align).trans (fail z hz)⟩
    intro _ eq
    cases eq
    exact err
  · exact ⟨.ok (),(fun _ eq => by cases eq),
      fun z hz => (probe (variantHardware h hz) w hs align).trans (run z hz)⟩

end Kernel.Proofs.Direct.UserAccess
