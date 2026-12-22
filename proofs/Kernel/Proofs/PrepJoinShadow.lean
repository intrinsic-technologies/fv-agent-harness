import Kernel.Proofs.Access
import X86Proofs.Instructions.Xor.Generated.RR.Form
import X86Proofs.Step.Decode.Legacy0
import X86Proofs.Step.Decode.Legacy0Opcode31
import X86Proofs.Step.PrefixScan

namespace Kernel.Proofs.Direct.PrepJoin.Shadow
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option backward.isDefEq.lazyWhnfCore true

theorem encoded : Encoded 0x2001e0 [0x31,0xc0] := by decide +kernel

variable {σ : Type}

def neutral (s : X86.State σ) : X86.State σ := {s with Current_Event := .No_Event}

def clear (s : X86.State σ) : X86.State σ :=
  {s with Event_Blocked := {s.Event_Blocked with MOVSS_BLOCKING := false}}

private theorem debug [X86.Get_CPUID_Value.Binding σ] [X86.Helpers.Unimplemented_Feature.Binding σ]
    (s : X86.State σ) (branch : Bool) (on : s.Event_Blocked.MOVSS_BLOCKING = true)
    (tf : s.RFLAGS.extractLsb' 8 1 = 0) :
    (Check_Debug_Traps branch).run s = (.ok (),s) := by
  have hg : (get : X86.Runtime.SpecM X86.Exception (X86.State σ) (X86.State σ)).run s =
      (.ok s,s) := rfl
  have ht : X86.RFLAGS.TF.run s = (.ok 0,s) := by
    change (Except.ok (ε := X86.Runtime.Error X86.Exception) (BitVec.extractLsb' 8 1 s.RFLAGS),s) = _
    rw [tf]
  have hc : X86.IA32_DEBUGCTL.BTF.run s = (.ok (BitVec.extractLsb' 1 1 s.IA32_DEBUGCTL),s) := rfl
  unfold Check_Debug_Traps
  rw [accelerated_eq_self]
  unfold Check_Debug_Traps.source
  simp only [specM_bind_run _ _ hg,specM_bind_run _ _ ht,specM_bind_run _ _ hc,
    on,HAnd.hAnd,AndOp.and,strictAnd,HOr.hOr,OrOp.or,strictOr,
    BitVec.reduceBEq,Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte,
    pure_bind,specM_pure_run]

variable [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ] [events : Handle_Vectored_Event.Semantics σ]

theorem deferred (s : X86.State σ) (sti : s.Event_Blocked.STI_BLOCKING = false)
    (on : s.Event_Blocked.MOVSS_BLOCKING = true)
    (event : s.Current_Event = .No_Event ∨ s.Current_Event = .Interrupt_Event ∨
      s.Current_Event = .NMI_Event) :
    Handle_Asynchronous_Event.run s = (.ok false,s) := by
  rcases event with he|he|he
  · exact handleAsynchronousEvent_run s he sti
  all_goals
    unfold Handle_Asynchronous_Event
    rw [accelerated_eq_self]
    simp only [Handle_Asynchronous_Event.source,X86.RFLAGS.IF,X86.Event_Blocked.setSTI_BLOCKING]
    simp [get,getThe,liftM,bind,ExceptT.bind,ExceptT.run,ExceptT.mk,StateT.bind,
      ExceptT.bindCont,MonadStateOf.get,monadLift,MonadLift.monadLift,pure,ExceptT.pure,
      StateT.pure,StateT.get,ExceptT.lift,Functor.map,StateT.map,Bind.bind,modify,modifyGet,
      MonadStateOf.modifyGet,StateT.modifyGet,he,on,x86_runtime,HOr.hOr,OrOp.or,strictOr,
      HAnd.hAnd,AndOp.and,strictAnd]
    rw [← he,← sti,← on]

private theorem runOn (s t : X86.State σ) (core : ReadyToStepCore (neutral (clear s)))
    (on : s.Event_Blocked.MOVSS_BLOCKING = true)
    (event : s.Current_Event = .No_Event ∨ s.Current_Event = .Interrupt_Event ∨
      s.Current_Event = .NMI_Event)
    (fetch : Fetch_And_Execute.run (beforeFetch s) = some (.ok (),t))
    (mode : In64BitMode t) :
    Step.run s = some (.ok (),finishStep (clear t)) := by
  unfold Step
  simp only [partialSpecM_get_bind_run,partialSpecM_modify_bind_run,
    partialSpecM_liftTotal_modify_bind_run,X86.Concurrent_Exception.setvalid,
    X86.Default_Error_Code.assign,x86_runtime,pure_bind]
  refine (partialSpecM_bind_run _ _ (t := finishStep (clear t)) (value := ()) ?_).trans ?_
  · apply partialSpecM_tryCatch_run
    refine (partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _
      (deferred (resetStepFields s) core.sti on event))).trans ?_
    simp only [Bool.not_false,↓reduceIte,partialSpecM_get_bind_run]
    simp only [show (resetStepFields s).Thread_Status = .THREAD_ACTIVE from core.active]
    refine (partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _
      (inPVIMode_run (resetStepFields s) core.cr4))).trans ?_
    refine (partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _
      (inVMEMode_run (resetStepFields s) core.cr4))).trans ?_
    have hvif : X86.RFLAGS.VIF.run (resetStepFields s) =
        (.ok (BitVec.extractLsb' 19 1 s.RFLAGS),resetStepFields s) := rfl
    have hvip : X86.RFLAGS.VIP.run (resetStepFields s) =
        (.ok (BitVec.extractLsb' 20 1 s.RFLAGS),resetStepFields s) := rfl
    refine (partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _ hvif)).trans ?_
    refine (partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _ hvip)).trans ?_
    simp only [HOr.hOr,OrOp.or,strictOr,HAnd.hAnd,AndOp.and,strictAnd,
      Bool.false_or,Bool.false_and,Bool.false_eq_true,↓reduceIte]
    have hd := debug (resetStepFields s) s.Branch_Taken on core.tf.tf
    refine (partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _ hd)).trans ?_
    refine (partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _
      (setRF_zero_run (resetStepFields s) core.rf))).trans ?_
    simp only [partialSpecM_modify_bind_run]
    refine (partialSpecM_bind_run _ _ fetch).trans ?_
    simp only [on,↓reduceIte]
    have expire : (X86.Event_Blocked.setMOVSS_BLOCKING false).run t = (.ok (),clear t) := rfl
    refine (partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _ expire)).trans ?_
    simp only [partialSpecM_get_bind_run]
    by_cases advance : (!(clear t).Branch_Taken && !(clear t).Repeat_String_Operation &&
        !(clear t).«MSRLIST::In_Process») = true
    · simp only [advance,↓reduceIte,finishStep]
      simp only [X86.RIP.assign]
      have hm : In64BitMode {clear t with RIP := (clear t).Next_IP} := mode.of_cs_lma_eq rfl rfl
      refine (partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _ hm)).trans ?_
      simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,partialSpecM_pure_run]
    · simp only [advance,Bool.false_eq_true,↓reduceIte,finishStep,partialSpecM_pure_run]
  · rfl

def fetched (s : X86.State σ) : X86.State σ :=
  let t := afterFetches (beforeFetch s) 3
  let ax : Operand 32 := .reg 0
  writeOutputs t ax (xorSpec (oracleBit t.oracle) (ax.read t) (ax.read t)) 1 (BitVec.add s.RIP 2#64)

theorem fetch [MemoryModel σ]
    (s : X86.State σ) (cpu : CpuReady s) (features : DecoderFeatures s)
    (hf : MemoryModel.FetchReady (beforeFetch s)) (rep : s.Repeat_String_Operation = false)
    (code : BytesAt s s.RIP [0x31,0xc0]) (low : s.RIP.toNat + 2 ≤ memoryLimit σ) :
    Fetch_And_Execute.run (beforeFetch s) = some (.ok (),fetched s) := by
  have hc : BytesAt (beforeFetch s) (beforeFetch s).RIP [0x31,0xc0] := code
  have f1 : (Mem_Fetch s.RIP 8).run (afterFetches (beforeFetch s) 1) =
      (.ok 0x31,afterFetches (beforeFetch s) 2) := by
    have := memFetch_run_of_bytesAt (beforeFetch s) 1 hf hc low 0 (by simp) (by decide)
    rwa [show BitVec.add (beforeFetch s).RIP (BitVec.ofNat 64 0) = (beforeFetch s).RIP
      from BitVec.add_zero _] at this
  have f2 : (Mem_Fetch (BitVec.add s.RIP 1#64) 8).run (afterFetches (beforeFetch s) 2) =
      (.ok 0xc0,afterFetches (beforeFetch s) 3) :=
    memFetch_run_of_bytesAt (beforeFetch s) 2 hf hc low 1 (by simp) (by decide)
  have mode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 cpu.cs cpu.efer.lma
  have feats : DecoderFeatures (afterFetches (beforeFetch s) 3) :=
    DecoderFeatures.of_sameControls (s := s) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ features
  have decode := decodeLegacy0_run_of_opcode31 _ _ _ (legacyContext s.DS) rfl f1 (mode 2)
  rw [decodeLegacy0Opcode31_run_of_register _ _ _ _ 0xc0 rfl (mode 3) feats f2,
    xor_r_r_form _ _ _ _ _ (mode 3) 32 (by decide) (legacyContext_operand_size s.DS) rfl] at decode
  have scan := fetchAndExecute_scan_legacy0_of_fetchReady (beforeFetch s) hf [] 0x31 [0xc0]
    (by simp) (legacyOpcode_of_check _ ⟨by decide,by decide⟩) (by simp) hc low
  rw [scanContext_nil,List.length_nil,show BitVec.add (beforeFetch s).RIP (BitVec.ofNat 64 0)
    = (beforeFetch s).RIP from BitVec.add_zero _] at scan
  apply eq_of_finishDecoded (p := scanPreservesRepeat 0x31 (legacyContext s.DS))
    (fun t : X86.State σ => some (Except.ok (),t))
  · exact rep
  rw [scan]
  exact completeDecoded_run_ok _ _ decode

def result (s : X86.State σ) : X86.State σ := finishStep (clear (fetched s))

theorem step [MemoryModel σ] (s : X86.State σ) (core : ReadyToStepCore (neutral (clear s)))
    (cpu : CpuReady s) (features : DecoderFeatures s) (model : MemoryModel.ModelReady s)
    (on : s.Event_Blocked.MOVSS_BLOCKING = true)
    (event : s.Current_Event = .No_Event ∨ s.Current_Event = .Interrupt_Event ∨
      s.Current_Event = .NMI_Event)
    (rep : s.Repeat_String_Operation = false) (code : BytesAt s s.RIP [0x31,0xc0])
    (low : s.RIP.toNat + 2 ≤ memoryLimit σ) :
    X86.Machine.step s translation events = some (.next (result s)) := by
  have decoded := fetch s cpu features (MemoryModel.modelReady_fetchReady model) rep code low
  have mode : In64BitMode (fetched s) := in64BitMode_of_flatCode64 cpu.cs cpu.efer.lma
  unfold X86.Machine.step
  rw [runOn _ _ core on event decoded mode]
  rfl

end Kernel.Proofs.Direct.PrepJoin.Shadow
