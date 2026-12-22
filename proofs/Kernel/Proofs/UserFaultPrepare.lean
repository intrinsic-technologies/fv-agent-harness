import Kernel.Proofs.Translate
import X86Proofs.Step.Exception

namespace Kernel.Proofs.Direct.UserFault
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option pp.structureInstances false

def canonical48 (a : Addr) : Addr :=
  if a.extractLsb' 47 1 == 0 then
    Runtime.concatBits (leftSize := 16) (rightSize := 48) 0 (a.extractLsb' 0 48)
  else
    Runtime.concatBits (leftSize := 16) (rightSize := 48) 0xffff (a.extractLsb' 0 48)

def prepared (s : BusCpu) (lam : Bool) (v : Int) (a : Addr) : BusCpu :=
  {s with
    CR2 := if v == PF_Exception then (if lam then canonical48 a else a) else s.CR2
    Double_Fault_Contributory_Exception :=
      if v == DF_Exception then s.Concurrent_Exception.vector else s.Double_Fault_Contributory_Exception
    IA32_DEBUGCTL := if v == DB_Exception then
        Runtime.setSlice (Runtime.setSlice s.IA32_DEBUGCTL 0 1 0) 1 1 0
      else s.IA32_DEBUGCTL}

def completed (s : BusCpu) : BusCpu :=
  {s with Concurrent_Exception := {s.Concurrent_Exception with valid := false}}

variable {s t : BusCpu} {lam : Bool} {v : Int} {a : Addr} {code : BitVec 32}

theorem set_canonical [inst : Bindings] (hc : Walk.Machine inst s) (a : Addr) :
    (Set_Canonical_Wrt_Paging_Mode a).run s = (.ok (canonical48 a),s) := by
  have hp : (X86.CR0.PG (exception := X86.Exception)).run s = (.ok (1#1),s) := by
    change (Except.ok (s.CR0.extractLsb' 31 1),s) = _
    rw [hc.cr0]; rfl
  have he : X86.CR4.PAE.run s = (.ok (1#1),s) := by
    change (Except.ok (s.CR4.extractLsb' 5 1),s) = _
    rw [hc.cr4]; rfl
  have hl : X86.CR4.LA57.run s = (.ok (0#1),s) := by
    change (Except.ok (s.CR4.extractLsb' 12 1),s) = _
    rw [hc.cr4]; rfl
  unfold Set_Canonical_Wrt_Paging_Mode
  spec_bind_with hp
  spec_bind_with he
  spec_bind_with (show (get : Walk.Action BusCpu).run s = (.ok s,s) from rfl)
  rw [hc.lme]
  spec_bind_rfl!
  spec_bind_with hl
  spec_bind_with (show (pure 48 : Walk.Action Int).run s = (.ok 48,s) from rfl)
  spec_bind_with (show (Runtime.requireSliceLow a 47 1 : Walk.Action (BitVec 1)).run s =
    (.ok (a.extractLsb' 47 1),s) from rfl)
  unfold canonical48
  split <;> rfl

variable [inst : Bindings] [Handle_Vectored_Event.Semantics Uart.Bus]

private theorem page_lam (hc : Walk.Machine inst s) (mode : In64BitMode s)
    (cpuid : CPUID_LAM.run s = (.ok true,s)) (con : s.Concurrent_Exception.valid = false)
    (delivery : (Handle_Vectored_Event.interpreted .Hardware_Exception PF_Exception code s.RIP).run
      {s with CR2 := canonical48 a} = (.ok (),t)) :
    (Handle_Exception PF_Exception a code).run s = some (.ok (),completed t) := by
  unfold Handle_Exception
  have check : (Runtime.assert (Runtime.inRange PF_Exception 0 255) :
      Runtime.PartialSpecM X86.Exception BusCpu Unit).run s = some (.ok (),s) := rfl
  rw [partialSpecM_bind_run _ _ check]
  simp only [show (PF_Exception == PF_Exception) = true from rfl, ↓reduceIte, bind_assoc]
  rw [partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _ cpuid),
    partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _ mode)]
  simp only [HAnd.hAnd, AndOp.and, strictAnd, Bool.true_and, ↓reduceIte, pure_bind]
  rw [partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _ (set_canonical hc a))]
  simp only [X86.CR2.assign,partialSpecM_liftTotal_modify_bind_run]
  rw [partialSpecM_bind_run _ _ (partialSpecM_tryCatch_run _ _ ?body)]
  · rfl
  case body =>
    simp only [partialSpecM_get_bind_run,con,Bool.false_eq_true,↓reduceIte,
      show (PF_Exception == DF_Exception) = false from rfl,
      show (PF_Exception == DB_Exception) = false from rfl]
    exact partialSpecM_liftTotal_run _ delivery

private theorem double (con : s.Concurrent_Exception.valid = false)
    (delivery : (Handle_Vectored_Event.interpreted .Hardware_Exception DF_Exception code s.RIP).run
      {s with Double_Fault_Contributory_Exception := s.Concurrent_Exception.vector} = (.ok (),t)) :
    (Handle_Exception DF_Exception a code).run s = some (.ok (),completed t) := by
  unfold Handle_Exception
  have check : (Runtime.assert (Runtime.inRange DF_Exception 0 255) :
      Runtime.PartialSpecM X86.Exception BusCpu Unit).run s = some (.ok (),s) := rfl
  rw [partialSpecM_bind_run _ _ check]
  simp only [show (DF_Exception == PF_Exception) = false from rfl,Bool.false_eq_true,↓reduceIte]
  rw [partialSpecM_bind_run _ _ (partialSpecM_tryCatch_run _ _ ?body)]
  · rfl
  case body =>
    simp only [partialSpecM_get_bind_run,con,Bool.false_eq_true,↓reduceIte,
      show (DF_Exception == DF_Exception) = true from rfl,
      X86.Double_Fault_Contributory_Exception.assign,partialSpecM_liftTotal_modify_bind_run]
    exact partialSpecM_liftTotal_run _ delivery

private theorem debug (con : s.Concurrent_Exception.valid = false) (dr : s.DR7 = 0x400)
    (delivery : (Handle_Vectored_Event.interpreted .Hardware_Exception DB_Exception code s.RIP).run
      (prepared s false DB_Exception a) = (.ok (),t)) :
    (Handle_Exception DB_Exception a code).run s = some (.ok (),completed t) := by
  have clear : Runtime.setSlice s.DR7 13 1 0 = s.DR7 := by rw [dr]; rfl
  unfold Handle_Exception
  have check : (Runtime.assert (Runtime.inRange DB_Exception 0 255) :
      Runtime.PartialSpecM X86.Exception BusCpu Unit).run s = some (.ok (),s) := rfl
  rw [partialSpecM_bind_run _ _ check]
  simp only [show (DB_Exception == PF_Exception) = false from rfl,Bool.false_eq_true,↓reduceIte]
  rw [partialSpecM_bind_run _ _ (partialSpecM_tryCatch_run _ _ ?body)]
  · rfl
  case body =>
    simp only [partialSpecM_get_bind_run,con,Bool.false_eq_true,↓reduceIte,
      show (DB_Exception == DF_Exception) = false from rfl,
      show (DB_Exception == DB_Exception) = true from rfl,
      X86.DR7.setGD,X86.IA32_DEBUGCTL.setLBR,X86.IA32_DEBUGCTL.setBTF,
      partialSpecM_liftTotal_modify_bind_run,clear]
    exact partialSpecM_liftTotal_run _ delivery

theorem handle (hc : Walk.Machine inst s) (flat : FlatCode64 s.CS)
    (con : s.Concurrent_Exception.valid = false) (dr : s.DR7 = 0x400)
    (feat : Prelude.ReportsCPUFeature inst.processor s CPUID_LAM_Encoding lam)
    (valid : Runtime.inRange v 0 255 = true)
    (delivery : (Handle_Vectored_Event.interpreted .Hardware_Exception v code s.RIP).run
      (prepared s lam v a) = (.ok (),t)) :
    (Handle_Exception v a code).run s = some (.ok (),completed t) := by
  by_cases pf : v = PF_Exception
  · subst v
    have mode := in64BitMode_of_flatCode64 flat hc.lma
    have cpu : CPUID_LAM.run s = (.ok lam,s) := readCPUIDFeature_run feat
    cases lam
    · exact handleException_run_pf s t a code con cpu mode delivery
    · exact page_lam hc mode cpu con delivery
  by_cases df : v = DF_Exception
  · subst v; exact double con delivery
  by_cases db : v = DB_Exception
  · subst v; exact debug con dr delivery
  simp only [prepared,beq_iff_eq,pf,df,db,↓reduceIte] at delivery
  exact handleException_run_hardware s t v a code valid (by simp [pf]) (by simp [df])
    (by simp [db]) con delivery

end Kernel.Proofs.Direct.UserFault
