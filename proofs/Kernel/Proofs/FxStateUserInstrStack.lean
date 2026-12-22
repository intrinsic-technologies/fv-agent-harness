import Kernel.Proofs.FxStateUserInstrPure
import Kernel.Proofs.FxStateTags
import X86Proofs.Instructions.Ffree.Operation
import X86Proofs.Instructions.Fnclex.Operation
import X86Proofs.Instructions.Fninit.Operation
import X86Proofs.Instructions.Fdecstp.Operation
import X86Proofs.Instructions.Fincstp.Operation

namespace Kernel.Proofs.Direct.UserInstr.Fx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 260000
set_option backward.isDefEq.lazyWhnfCore false

theorem Uniform.effect {m : Action Unit} {f : BusCpu → BusCpu}
    (run : ∀ s, m.run s = (.ok (),f s))
    (post : ∀ s, Preserves s (f s)) (same : ∀ s z, f (overlay s z) = overlay (f s) z) :
    Uniform m := by
  intro s _
  refine ⟨_,_,.done () (post s),?_⟩
  intro z
  rw [run,same]

theorem Uniform.checkPending :
    Uniform FP87.Check_For_Pending_Unmasked_Floating_Point_Exceptions := by
  intro s h
  by_cases es : fswES s.FP87_Status = 0
  · exact ⟨_,_,.done () (.refl s),fun z => checkPending_run (overlay s z) es⟩
  · exact ⟨_,_,.failed (e := mf) (.trap ⟨MF_Exception,0,0⟩ (by decide)) (.refl s),
      fun z => pending (overlay s z) h.cr0 es⟩

theorem Uniform.check (f mask : BitVec 6) : Uniform (FP.Check_Exceptions f mask) := by
  intro s h
  have p : Preserves s (flagged s f mask) := ⟨rfl,rfl,.refl _,flagged_keeps s f mask⟩
  by_cases safe : f &&& ~~~mask = 0
  · refine ⟨_,_,.done () p,?_⟩
    intro z
    rw [check_run (overlay s z) h.cr4,ite_eq_left safe]
    rfl
  · refine ⟨_,_,.simd p,?_⟩
    intro z
    rw [check_run (overlay s z) h.cr4,ite_eq_right safe]
    rfl

theorem Uniform.ldmxcsr (v : BitVec 32) : Uniform (Instructions.Operations.LDMXCSR v) := by
  intro s _
  by_cases valid : FxState.ValidMXCSR v
  · refine ⟨_,_,.done () (t := {s with MXCSR := v}) ⟨rfl,rfl,.refl _,fun _ => valid⟩,?_⟩
    intro z
    rw [load_run,ite_eq_left valid]
    rfl
  · refine ⟨_,_,.failed (e := gp) (.trap ⟨GP_Exception,0,0⟩ (by decide)) (.refl s),?_⟩
    intro z
    rw [load_run,ite_eq_right valid]

theorem Uniform.readSTi (k : Int) (ok : 0 ≤ k ∧ k < 8) : Uniform (FP87.Read_STi k) := by
  have e : k = ((BitVec.ofInt 3 k).toNat : Int) := by
    simp only [BitVec.toNat_ofInt]
    omega
  exact Uniform.read (fun s => readSTi_run s k _ e) (fun _ _ => rfl)

theorem Uniform.empty (k : Int) (ok : 0 ≤ k ∧ k < 8) : Uniform (FP87.Is_STi_Empty k) :=
  Uniform.read (fun s => isSTiEmpty_run s k ok) (fun _ _ => rfl)

theorem Uniform.writeSTi (k : Int) (ok : 0 ≤ k ∧ k < 8) (v : BitVec 80) :
    Uniform (ST_write k v) :=
  Uniform.effect (fun s => stWrite_run' s k ok v)
    (fun _ => ⟨rfl,rfl,.refl _,id⟩) (fun _ _ => rfl)

theorem Uniform.process (f : BitVec 6) : Uniform (FP87.Process_Exceptions f) :=
  Uniform.effect (fun s => FxState.process_run s f)
    (fun _ => ⟨rfl,rfl,.refl _,id⟩) (fun _ _ => rfl)

theorem Uniform.push : Uniform FP87.Push :=
  Uniform.effect push_run (fun _ => ⟨rfl,rfl,.refl _,id⟩) (fun _ _ => rfl)

theorem Uniform.pop : Uniform FP87.Pop :=
  Uniform.effect pop_run (fun _ => ⟨rfl,rfl,.refl _,id⟩) (fun _ _ => rfl)

theorem Uniform.ffree (i : BitVec 3) : Uniform (Instructions.Operations.FFREE i) :=
  Uniform.effect (fun s => ffree_operation s i)
    (fun _ => ⟨rfl,rfl,.refl _,id⟩) (fun _ _ => rfl)

theorem Uniform.fninit : Uniform Instructions.Operations.FNINIT :=
  Uniform.effect fninit_operation (fun _ => ⟨rfl,rfl,.refl _,id⟩) (fun _ _ => rfl)

theorem Uniform.fnclex : Uniform Instructions.Operations.FNCLEX :=
  Uniform.effect fnclex_operation (fun _ => ⟨rfl,rfl,.refl _,id⟩) (fun _ _ => rfl)

theorem Uniform.fdecstp : Uniform Instructions.Operations.FDECSTP :=
  Uniform.effect fdecstp_operation (fun _ => ⟨rfl,rfl,.refl _,id⟩) (fun _ _ => rfl)

theorem Uniform.fincstp : Uniform Instructions.Operations.FINCSTP :=
  Uniform.effect fincstp_operation (fun _ => ⟨rfl,rfl,.refl _,id⟩) (fun _ _ => rfl)

theorem Uniform.fnop : Uniform Instructions.Operations.FNOP := by
  intro s h
  by_cases es : fswES s.FP87_Status = 0
  · refine ⟨_,_,.done () (t := {s with
      oracle := oracleSkip s.oracle 4
      FP87_Status := fswCCOracle s.FP87_Status s.oracle}) ⟨rfl,rfl,.refl _,id⟩,?_⟩
    intro z
    exact fnop_operation (overlay s z) es
  · refine ⟨_,_,.failed (e := mf) (.trap ⟨MF_Exception,0,0⟩ (by decide)) (.refl s),?_⟩
    intro z
    unfold Instructions.Operations.FNOP
    exact specM_bind_run_error _ _ (pending (overlay s z) h.cr0 es)

end Kernel.Proofs.Direct.UserInstr.Fx
