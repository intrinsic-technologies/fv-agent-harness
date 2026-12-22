import Kernel.Proofs.EntryRestoreRepFetch
import Kernel.Proofs.Reuse

namespace Kernel.Proofs.Direct.EntryRestore.Rep
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Platform

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option backward.isDefEq.lazyWhnfCore true

variable {σ : Type}

theorem extract_clear (f : Addr) (i : Nat) (lt : i < 64) (ne : i ≠ 16) :
    (X86.Runtime.setSlice f 16 1 0).extractLsb' i 1 = f.extractLsb' i 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have zero : j = 0 := by omega
  subst j
  simp only [BitVec.getLsbD_extractLsb',Nat.add_zero]
  rw [getLsbD_setSlice _ _ _ _ _ lt]
  split
  · omega
  · rfl

theorem allowed {s : X86.State σ} (h : IRQ.Allowed (clearResumeFlag s)) :
    IRQ.Allowed s := by
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,?_⟩
  rcases h.2.2.2.2 with he | ⟨he,hm⟩ | he
  · exact .inl he
  · exact .inr (.inl ⟨he,(extract_clear s.RFLAGS 9 (by decide) (by decide)).symm.trans hm⟩)
  · exact .inr (.inr he)

irq_rule X86Proofs.checkDebugTraps_run_of_clearResumeFlag

theorem issueRun [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    (s t : X86.State σ) (h : IRQ.ArmedCore (clearResumeFlag s))
    (hfetch : Fetch_And_Execute.run (beforeFetch (clearResumeFlag s)) = some (.ok (), t))
    (hmode : In64BitMode t) :
    Step.run s = some (.ok (), finishStep t) := by
  unfold Step
  simp only [partialSpecM_get_bind_run, partialSpecM_modify_bind_run,
    partialSpecM_liftTotal_modify_bind_run, X86.Concurrent_Exception.setvalid,
    X86.Default_Error_Code.assign, x86_runtime, pure_bind]
  refine (partialSpecM_bind_run _ _ (t := finishStep t) (value := ()) ?_).trans ?_
  · apply partialSpecM_tryCatch_run
    have hs : IRQ.ArmedCore (clearResumeFlag (resetStepFields s)) := h.resetStepFields
    refine (partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _
      (IRQ.handle (resetStepFields s) (allowed hs.event) hs.sti))).trans ?_
    simp only [Bool.not_false, ↓reduceIte, partialSpecM_get_bind_run]
    simp only [show (resetStepFields s).Thread_Status = .THREAD_ACTIVE from hs.active]
    refine (partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _ (inPVIMode_run (resetStepFields s) hs.cr4))).trans ?_
    refine (partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _ (inVMEMode_run (resetStepFields s) hs.cr4))).trans ?_
    have hvif : X86.RFLAGS.VIF.run (resetStepFields s) =
        (.ok (BitVec.extractLsb' 19 1 s.RFLAGS), resetStepFields s) := rfl
    have hvip : X86.RFLAGS.VIP.run (resetStepFields s) =
        (.ok (BitVec.extractLsb' 20 1 s.RFLAGS), resetStepFields s) := rfl
    refine (partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _ hvif)).trans ?_
    refine (partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _ hvip)).trans ?_
    simp only [HOr.hOr, OrOp.or, strictOr, HAnd.hAnd, AndOp.and, strictAnd,
      Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hd := IRQ.Library.X86Proofs.checkDebugTraps_run_of_clearResumeFlag
      (resetStepFields s) s.Branch_Taken hs
    refine (partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _ hd)).trans ?_
    refine (partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _ (show
      (X86.RFLAGS.setRF 0).run (resetStepFields s) = (.ok (),clearResumeFlag (resetStepFields s)) from rfl))).trans ?_
    simp only [partialSpecM_modify_bind_run]
    refine (partialSpecM_bind_run _ _ hfetch).trans ?_
    simp only [show s.Event_Blocked.MOVSS_BLOCKING = false from h.movss, Bool.false_eq_true, ↓reduceIte, partialSpecM_get_bind_run]
    by_cases ha : (!t.Branch_Taken && !t.Repeat_String_Operation && !t.«MSRLIST::In_Process») = true
    · simp only [ha, ↓reduceIte, finishStep]
      simp only [X86.RIP.assign]
      have hm : In64BitMode { t with RIP := t.Next_IP } := hmode.of_cs_lma_eq rfl rfl
      refine (partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _ hm)).trans ?_
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, partialSpecM_pure_run]
    · simp only [ha, Bool.false_eq_true, ↓reduceIte, finishStep, partialSpecM_pure_run]
  · rfl

theorem step [PhysicalMemory σ] [inst : Bindings]
    [translation : Translate_Linear_To_Physical.Semantics σ]
    [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    (k : Op) (p : Addr) (s : X86.State σ) (stride : Prelude.UnitStringStride inst)
    (h : IRQ.ArmedCore (clearResumeFlag s)) (msr : s.«MSRLIST::In_Process» = false)
    (model : MemoryModel.ModelReady (clearResumeFlag s)) (feat : DecoderFeatures (clearResumeFlag s))
    (code : BytesAt (clearResumeFlag s) s.RIP k.bytes)
    (low : s.RIP.toNat + k.bytes.length ≤ memoryLimit σ)
    (df : DirectionFlagClear (clearResumeFlag s).RFLAGS)
    (nz : regRcx s ≠ 0) (wr : MappedWrite p k.bits (stage k s)) :
    X86.Machine.step s translation events = some (.next (result k p s)) := by
  have exec := fetch k p s stride (MemoryModel.modelReady_fetchReady model) feat code low df nz wr
  have mode : In64BitMode (iteration k p s) := in64BitMode_of_flatCode64 h.cs h.lma
  unfold X86.Machine.step
  rw [issueRun s _ h exec mode, finish k p s msr]
  rfl

end Kernel.Proofs.Direct.EntryRestore.Rep
