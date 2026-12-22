import Kernel.Proofs.PrepRamUserInstrPortDispatch
import Kernel.Proofs.PrepMsrUserInstrPermission

namespace Kernel.Proofs.Direct.UserInstr.Strings
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec UserAccess
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option pp.structureInstances false
set_option pp.maxSteps 250

variable {a : Int} {width : Nat} {s : BusCpu} {i : Fin 16}

theorem PortWidth.bytes (w : PortWidth width) :
    (↑(width / 8 : Nat) : Int) = 1 ∨ (↑(width / 8 : Nat) : Int) = 2 ∨
      (↑(width / 8 : Nat) : Int) = 4 := by
  rcases w with rfl | rfl | rfl <;> decide

def portBegin (a : Int) (repeated : Bool) (s : BusCpu) : BusCpu :=
  {s with Repeat_String_Operation :=
    if repeated && count a (rcx.read s) == 0 then false else s.Repeat_String_Operation}

def portEnd (a : Int) (repeated : Bool) (s : BusCpu) : BusCpu :=
  dataAccess (dataAccess (portBegin a repeated s) "load") "load"

variable [inst : Bindings]

theorem portOnce_run (io : PortBitmap s.external.ram) (hw : UserState.Hardware inst i s)
    (priv : s.RFLAGS.extractLsb' 12 2 = 0) (w : PortWidth width) (act : Walk.Action Unit) :
    (portOnce width act).run s = (.error gp,dataAccess (dataAccess s "load") "load") := by
  unfold portOnce
  simp only [stdZeroExtend_eq_pure (n := 16) (target := 32) _ (by decide),pure_bind]
  rw [specM_bind_run _ _ (dx_run s),specM_bind_run _ _ (divide width s)]
  exact specM_bind_run_error _ _ (io.denied hw priv _ _ w.bytes)

theorem portRep_run (hs : Prelude.UnitStringStride inst) (io : PortBitmap s.external.ram)
    (hw : UserState.Hardware inst i s) (priv : s.RFLAGS.extractLsb' 12 2 = 0)
    (ha : AddressSize a) (w : PortWidth width) (act : Walk.Action Unit) :
    (portRep a width act).run s = (.error gp,portEnd a true s) := by
  unfold portRep
  simp only [assert_of_true ha.le,assert_of_true ha.ge,
    stdZeroExtend_eq_pure (n := 16) (target := 32) _ (by decide),pure_bind,bind_assoc]
  rw [specM_bind_run _ _ (rcx_run s)]
  cases hc : (count a (rcx.read s) == 0) with
  | true =>
    let t := {s with Repeat_String_Operation := false}
    have ht : UserState.Hardware inst i t := entry_hardware hw 0 s.Next_IP false
    have finish : portEnd a true s = dataAccess (dataAccess t "load") "load" := by
      unfold portEnd portBegin
      rw [hc]
      rfl
    rw [finish]
    unfold count at hc
    simp only [hc,↓reduceIte]
    refine (specM_bind_run (modify (fun u : BusCpu => {u with Repeat_String_Operation := false}) :
      Walk.Action Unit) _ (s := s) (t := t) rfl).trans ?_
    rw [specM_bind_run _ _ (dx_run t),specM_bind_run _ _ (divide width t)]
    exact specM_bind_run_error _ _ (io.denied (s := t) ht priv _ _ w.bytes)
  | false =>
    have finish : portEnd a true s = dataAccess (dataAccess s "load") "load" := by
      unfold portEnd portBegin
      rw [hc]
      rfl
    have pos := count_pos hc
    unfold count at hc pos
    rw [finish]
    simp only [hc,Bool.false_eq_true,↓reduceIte]
    rw [specM_bind_run _ _ (getRepeatStringStride_run hs s _ _ pos)]
    rw [specM_bind_run _ _ (dx_run s),specM_bind_run _ _ (divide width s)]
    exact specM_bind_run_error _ _ (io.denied hw priv _ _ w.bytes)

variable {c : Instruction_Context}

theorem portStep (hs : Prelude.UnitStringStride inst) (io : PortBitmap s.external.ram)
    (hw : UserState.Hardware inst i s) (priv : s.RFLAGS.extractLsb' 12 2 = 0)
    (ha : AddressSize c.address_size) (w : PortWidth width) (input repeated : Bool) :
    Iteration i s (portAction c input repeated width) := by
  let u := record (portEnd c.address_size repeated s) ["load","load"] []
  refine ⟨.error gp,u,⟨?_,.refl _,fun _ hx => (List.not_mem_nil hx).elim⟩,?_⟩
  · rintro e he
    cases he
    exact gpFault
  intro z v
  have hz := variantHardware hw v
  have iz := io.variant v
  have pz : z.RFLAGS.extractLsb' 12 2 = 0 := by obtain ⟨_,_,_,_,rfl⟩ := v; exact priv
  have run : (portAction c input repeated width).run z =
      (.error gp,portEnd c.address_size repeated z) := by
    cases repeated with
    | true => exact portRep_run hs iz hz pz ha w _
    | false => exact portOnce_run iz hz pz w _
  rw [run]
  obtain ⟨_,_,_,_,rfl⟩ := v
  rfl

theorem PortPlan.replay {ip : Addr} {n j : Nat} {keep input : Bool} {x : BitVec 8}
    (plan : PortPlan i s ip c n j input) (op : Opcode i s false c ip x n j keep)
    (d : DecoderState inst i s) (ports : PortBitmap s.external.ram) : PathReplay i s := by
  rcases plan with path | ⟨width,repeated,w,run⟩
  · exact path
  cases lock : c.lock_prefix_present with
  | true =>
    refine (op.ud d.ready ?_).path
    intro z v
    have result := run z v
    rw [lock] at result
    exact result
  | false =>
    have ha : AddressSize c.address_size := op.legacy.2.2.symm ▸ addressSize c
    have hw := entry_hardware d.hardware j (ip + 1) s.Repeat_String_Operation
    refine liftIteration op d (Canonical.next (k := 1) (op.low d) (by decide)) (k := j)
      (portStep (s := beginAt s j (ip + 1)) (stride d) ports hw d.ready.fields.iopl ha w input repeated) ?_
    intro z v
    have result := run z v
    rw [lock] at result
    exact result

end Kernel.Proofs.Direct.UserInstr.Strings
