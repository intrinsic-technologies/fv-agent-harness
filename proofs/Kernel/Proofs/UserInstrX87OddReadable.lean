import Kernel.Proofs.UserInstrX87OddStage

namespace Kernel.Proofs.Direct.UserInstr.X87Odd
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open UserAccess
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable [inst : Bindings] {n : Nat} {s : BusCpu} {i : Fin 16} {seg : Segment} {off a : Addr}

theorem readProbe (h : UserState.Hardware inst i s) (w : Width n)
    (hs : SegmentOK seg off a) :
    (Check_Logical_Address_Is_Readable seg off n).run s =
    (request seg off n .Normal_Alignment .Memory_Read false (fun _ => pure ())).run s := by
  have ht : Walk.Machine inst (afterFetches s 1) := h.machine.transfer rfl
  have wb := w.bounds
  have pos : 0 < (logical s seg off n).num_bytes := by
    change (0 : Int) < (↑(n/8 : Nat) : Int)
    omega
  have lin := linear ht h.flat (logical s seg off n) a hs pos .Normal_Alignment false
  have hp : decide ((n : Int) > 0) = true := decide_eq_true (by omega)
  unfold Check_Logical_Address_Is_Readable request
  rw [specM_bind_run _ _ (checkReadPermission_run_of_mode s seg
    (in64BitMode_of_flatCode64 h.flat h.machine.lma))]
  rw [stdPositiveRemainder_eq_pure (by omega : 0 ≤ (n : Int)) (by decide),
    show (n : Int) % 8 = 0 by omega]
  simp only [hp,pure_bind,beq_self_eq_true,assert_of_true]
  have getEq : (get : Walk.Action BusCpu).run (afterFetches s 1) =
      (.ok (afterFetches s 1),afterFetches s 1) := rfl
  rw [specM_bind_run _ _ (create s seg off w),specM_bind_run _ _ getEq,
    specM_bind_run _ _ (create s seg off w),specM_bind_run _ _ getEq]
  rcases linearCases (logical s seg off n) a .Normal_Alignment with ⟨_,_,eq⟩ | eq <;> rw [eq] at lin
  · rw [specM_bind_run_error _ _ lin,specM_bind_run_error _ _ lin]
  · rw [specM_bind_run _ _ lin,specM_bind_run _ _ lin,specM_bind_run _ _ (divide n _)]
    let rest : Walk.Action Unit := do
      let _ ← Translate_Linear_To_Physical.interpreted (linearize (logical s seg off n) a)
        .Memory_Read
      pure ()
    exact (specM_bind_run _ (fun _ => rest)
      (debugCheck_run false a (↑(n/8 : Nat)) (afterFetches s 1) h.debug)).symm

theorem readCheck (h : UserState.Hardware inst i s) (holes : Holes s.external.ram)
    (backed : UserRun.SlotBacked s.external.ram i) (hs : SegmentOK seg off a) (w : Width n) :
    ∃ r : Except UserAccess.Fault Unit, (∀ e, r = .error e → DataFault e) ∧ ∀ z, Prefix.Variant i s z →
      (Check_Logical_Address_Is_Readable seg off n).run z = (r,afterFetches z 1) := by
  rcases prepare h holes backed hs w .Normal_Alignment .Memory_Read false (fun _ => pure ())
    with ⟨e,err,fail⟩ | ⟨_,_,_,run⟩
  · refine ⟨.error e,?_,fun z hz => (readProbe (variantHardware h hz) w hs).trans (fail z hz)⟩
    intro _ eq
    cases eq
    exact err
  · exact ⟨.ok (),(fun _ eq => by cases eq),
      fun z hz => (readProbe (variantHardware h hz) w hs).trans (run z hz)⟩

variable {esc keep : Bool} {c : Instruction_Context} {ip : Addr} {x : BitVec 8} {j : Nat}
  {op : Opcode i s esc c ip x n j keep} {t : BusCpu} {e : MemEffect}

theorem Stage.readable {N : Nat} {k : Unit → Fx.Action Unit} (d : DecoderState inst i s)
    (stage : Stage op t e (Check_Logical_Address_Is_Readable seg off N >>= k))
    (good : Good i s t e) (hs : SegmentOK seg off a) (w : Width N)
    (cont : Stage op (afterFetches t 1) e (k ()) → PathReplay i s) : PathReplay i s := by
  have acc := accessAt d good
  obtain ⟨r,bad,run⟩ := readCheck acc.hardware acc.holes acc.backed hs w
  cases r with
  | error err =>
    refine Stage.fault op (T := afterFetches t 1) d ⟨good.safe,good.mx,good.confined⟩
      (stops (bad err rfl)) ?_
    intro z vz
    rw [stage z vz,specM_bind_run_error _ _ (run _ (variantAt good vz))]
    obtain ⟨_,_,_,_,rfl⟩ := vz
    rfl
  | ok u =>
    refine cont ?_
    intro z vz
    rw [stage z vz,specM_bind_run _ _ (run _ (variantAt good vz))]
    obtain ⟨_,_,_,_,rfl⟩ := vz
    rfl

end Kernel.Proofs.Direct.UserInstr.X87Odd
