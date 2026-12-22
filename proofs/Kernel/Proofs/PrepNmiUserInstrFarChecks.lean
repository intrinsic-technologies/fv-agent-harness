import Kernel.Proofs.PrepNmiUserInstrFarClass
import Kernel.Proofs.UserFaultControl

namespace Kernel.Proofs.Direct.UserInstr.Branch
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open Kernel.Spec.Statement
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.maxSteps 500

variable {s : BusCpu} {sel : Segment_Selector}

theorem oldLong (flat : FlatCode64 s.CS) (lma : s.IA32_EFER.LMA = 1) :
    ∃ bit, (Segment_Descriptor.L.partial s.CS.descriptor : Walk.Action (BitVec 1)).run s =
      (.ok bit,s) := by
  have ok := flat.is64Bit s lma
  unfold Is_64Bit_Code_Segment at ok
  simp only [accelerated_eq_self] at ok
  unfold Is_64Bit_Code_Segment.source at ok
  simp only [bind,get,getThe,MonadStateOf.get,liftM,ExceptT.bind,ExceptT.run,ExceptT.mk,
    StateT.bind,ExceptT.bindCont,monadLift,MonadLift.monadLift,pure,ExceptT.pure,StateT.pure,
    StateT.get,ExceptT.lift,Functor.map,StateT.map,
    Segment_Descriptor.L.partial,readSlice_specM] at ok
  unfold Segment_Descriptor.L.partial
  rw [readSlice_specM]
  generalize (s.CS.descriptor.readSlice 53 1 : Except (Runtime.Error X86.Exception) _) = r at ok ⊢
  cases r with
  | ok bit => exact ⟨bit,rfl⟩
  | error e =>
    generalize Is_Code_Segment s.CS = ty at ok
    cases ty <;> cases congrArg Prod.fst ok

theorem codeAt_mode {σ : Type} (t : X86.State σ) (sel : Segment_Selector)
    (lma : t.IA32_EFER.LMA = 1) :
    (Is_64Bit_Code_Segment (codeAt sel)).run t = (.ok true,t) := by
  refine Eq.trans ?_ (RunNmi.ucs_mode t lma)
  unfold Is_64Bit_Code_Segment
  simp only [accelerated_eq_self,Is_64Bit_Code_Segment.source,Is_Code_Segment,codeAt]

theorem codeAt_flat (sel : Segment_Selector) : FlatCode64 (codeAt sel) := by
  refine ⟨fun _ h => codeAt_mode _ _ h,fun t off h => ?_⟩
  refine Eq.trans ?_ (RunNmi.ucs_flat.linear t off h)
  unfold Compute_Linear_Address
  rw [specM_bind_run _ _ (codeAt_mode t sel h),specM_bind_run _ _ (RunNmi.ucs_mode t h)]
  simp only [Is_System_Segment,Get_Segment_Base,codeAt]

theorem codeAt_code (sel : Segment_Selector) : Is_Code_Segment (codeAt sel) = .ok true := by
  simp only [Is_Code_Segment,codeAt,RunNmi.ucs,mkBootSeg,Segment_Descriptor.S.partial,
    Segment_Descriptor.Code.partial,readSlice_ofValue,pure_bind]
  rfl

theorem codeAt_long (s : BusCpu) (sel : Segment_Selector) :
    (Segment_Descriptor.L.partial (codeAt sel).descriptor : Walk.Action (BitVec 1)).run s =
      (.ok 1,s) := by
  simp only [Segment_Descriptor.L.partial,codeAt,RunNmi.ucs,mkBootSeg,readSlice_ofValue]
  rfl

theorem codeAt_default (s : BusCpu) (sel : Segment_Selector) :
    (Segment_Descriptor.D.partial (codeAt sel).descriptor : Walk.Action (BitVec 1)).run s =
      (.ok 0,s) := by
  simp only [Segment_Descriptor.D.partial,codeAt,RunNmi.ucs,mkBootSeg,readSlice_ofValue]
  rfl

theorem codeAt_accessed (s : BusCpu) (sel : Segment_Selector) :
    (Segment_Descriptor.A.partial (codeAt sel).descriptor : Walk.Action (BitVec 1)).run s =
      (.ok 1,s) := by
  simp only [Segment_Descriptor.A.partial,codeAt,RunNmi.ucs,mkBootSeg,readSlice_ofValue]
  rfl

theorem codeAt_present (s : BusCpu) (sel : Segment_Selector) :
    (Segment_Descriptor.P.partial (codeAt sel).descriptor : Walk.Action (BitVec 1)).run s =
      (.ok 1,s) := by
  simp only [Segment_Descriptor.P.partial,codeAt,RunNmi.ucs,mkBootSeg,readSlice_ofValue]
  rfl

theorem codeAt_privilege (s : BusCpu) (sel : Segment_Selector) :
    (Segment_Descriptor.DPL.partial (codeAt sel).descriptor : Walk.Action (BitVec 2)).run s =
      (.ok 3,s) := by
  simp only [Segment_Descriptor.DPL.partial,codeAt,RunNmi.ucs,mkBootSeg,readSlice_ofValue]
  rfl

theorem codeAt_checks [inst : Bindings] {i : Fin 16} (hw : UserState.Hardware inst i s)
    (sel : Segment_Selector) : (Code_Segment_Checks (codeAt sel)).run s = (.ok (),s) := by
  obtain ⟨bit,old⟩ := oldLong hw.flat hw.machine.lma
  have l := codeAt_long s sel
  have d := codeAt_default s sel
  unfold Code_Segment_Checks
  spec_bind_with (liftM_run_of_ok (codeAt_code sel) s)
  spec_bind_with (get_run s)
  spec_bind_with l
  spec_bind_with d
  spec_bind_with (UserFault.fred hw.machine)
  spec_bind_with (get_run s)
  spec_bind_with l
  spec_bind_with (get_run s)
  spec_bind_with old
  simp (config := {decide := true}) only [hw.machine.lma,hw.cpl]
  spec_bind_with (codeAt_present s sel)
  rfl

end Kernel.Proofs.Direct.UserInstr.Branch
