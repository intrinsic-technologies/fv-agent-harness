import Kernel.Proofs.UserStepBusForms
import Kernel.Proofs.PrepNmiUserInstrTarget

namespace Kernel.Proofs.Direct.UserStepBus
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open X86.UserProcess (codeRange)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable [inst : Bindings] {i : Fin 16} {live : JobChannel.Startup.Window.Present}

private theorem atFetch {s : BusCpu} (h : Ready inst live i s) (k : Nat) :
    UserState.Hardware inst i (afterFetches (beforeFetch s) k) :=
  h.hw.transfer (by simp only [fixedPart,afterFetches,beforeFetch,resetStepFields]) (Frame.refl _)

omit inst in
private theorem opcodeLow {s : BusCpu} {bytes : List UInt8}
    (code : @CodeIn Uart.Bus _ (userLayout live i) (codeRange s.RIP bytes) s)
    (pos : 0 < bytes.length) : s.RIP.toNat < 2^45 := by
  have mapped : JobChannel.Startup.Window.IsMapped live (BitVec.add s.RIP 0#64).toNat :=
    (code _ (mem_codeRange _ _ 0 pos)).2.1
  rw [show BitVec.add s.RIP 0#64 = s.RIP from BitVec.add_zero _] at mapped
  exact Nat.lt_trans mapped.2.1 (by decide)

private theorem jcc_rel8_run (u v : BusCpu)
    (ip : BitVec 64) (ctx : Instruction_Context)
    (op disp : BitVec 8) (hlock : ctx.lock_prefix_present = false)
    (hrex2 : ctx.rex2_prefix_present = false)
    (hfetch : (Mem_Fetch (BitVec.add ip 1#64) 8).run u = (.ok disp, v))
    (hw : UserState.Hardware inst i v) (low : ip.toNat < 2^46) :
    (X86.Instructions.JO_RELBRb_0 (BitVec.add ip 1#64) ctx op).run u =
      (.ok (), branchState v (condHolds (op.extractLsb' 0 4) (StatusFlags.ofRFLAGS v.RFLAGS))
        (BitVec.add (BitVec.add ip 1#64) 1#64)
        (BitVec.add (BitVec.add (BitVec.add ip 1#64) 1#64) (disp.signExtend 64))) := by
  unfold X86.Instructions.JO_RELBRb_0
  refine (specM_bind_run _ _ hfetch).trans ?_
  spec_bind_rfl
  simp only [hrex2, hlock, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) (BitVec.add ip 1#64) 1)) _ (s := v)
    (value := BitVec.add (BitVec.add ip 1#64) 1#64) rfl).trans ?_
  exact UserInstr.Branch.conditional hw.machine hw.flat ctx (op.extractLsb' 0 4)
    (UserInstr.Branch.next ip 8) (disp.signExtend 64)
    (UserInstr.Branch.relative ip low disp (.inl rfl))

private theorem jcc_rel32_run (u v : BusCpu)
    (ip : BitVec 64) (ctx : Instruction_Context)
    (op : BitVec 8) (disp : BitVec 32) (hlock : ctx.lock_prefix_present = false)
    (hrex2 : ctx.rex2_prefix_present = false)
    (hfetch : (Mem_Fetch (BitVec.add ip 1#64) 32).run u = (.ok disp, v))
    (hw : UserState.Hardware inst i v) (low : ip.toNat < 2^46) :
    (X86.Instructions.JO_RELBRd_0 (BitVec.add ip 1#64) ctx op).run u =
      (.ok (), branchState v (condHolds (op.extractLsb' 0 4) (StatusFlags.ofRFLAGS v.RFLAGS))
        (BitVec.add (BitVec.add ip 1#64) 4#64)
        (BitVec.add (BitVec.add (BitVec.add ip 1#64) 4#64) (disp.signExtend 64))) := by
  unfold X86.Instructions.JO_RELBRd_0
  refine (specM_bind_run _ _ hfetch).trans ?_
  spec_bind_rfl
  simp only [hrex2, hlock, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) (BitVec.add ip 1#64) 4)) _ (s := v)
    (value := BitVec.add (BitVec.add ip 1#64) 4#64) rfl).trans ?_
  exact UserInstr.Branch.conditional hw.machine hw.flat ctx (op.extractLsb' 0 4)
    (UserInstr.Branch.next ip 32) (disp.signExtend 64)
    (UserInstr.Branch.relative ip low disp (.inr rfl))

private theorem jmp_rel8_run (u v : BusCpu)
    (ip : BitVec 64) (ctx : Instruction_Context)
    (disp : BitVec 8) (hlock : ctx.lock_prefix_present = false)
    (hrex2 : ctx.rex2_prefix_present = false)
    (hfetch : (Mem_Fetch (BitVec.add ip 1#64) 8).run u = (.ok disp, v))
    (hw : UserState.Hardware inst i v) (low : ip.toNat < 2^46) :
    (X86.Instructions.JMP_RELBRb_1 (BitVec.add ip 1#64) ctx).run u =
      (.ok (), jumpState v (BitVec.add (BitVec.add ip 1#64) 1#64)
        (BitVec.add (BitVec.add (BitVec.add ip 1#64) 1#64) (disp.signExtend 64))) := by
  unfold X86.Instructions.JMP_RELBRb_1
  refine (specM_bind_run _ _ hfetch).trans ?_
  spec_bind_rfl
  simp only [hrex2, hlock, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) (BitVec.add ip 1#64) 1)) _ (s := v)
    (value := BitVec.add (BitVec.add ip 1#64) 1#64) rfl).trans ?_
  exact UserInstr.Branch.unconditional hw.machine hw.flat hw.cpl ctx
    (UserInstr.Branch.next ip 8) (disp.signExtend 64)
    (UserInstr.Branch.relative ip low disp (.inl rfl))

private theorem jmp_rel32_run (u v : BusCpu)
    (ip : BitVec 64) (ctx : Instruction_Context)
    (disp : BitVec 32) (hlock : ctx.lock_prefix_present = false)
    (hrex2 : ctx.rex2_prefix_present = false)
    (hfetch : (Mem_Fetch (BitVec.add ip 1#64) 32).run u = (.ok disp, v))
    (hw : UserState.Hardware inst i v) (low : ip.toNat < 2^46) :
    (X86.Instructions.JMP_RELBRd (BitVec.add ip 1#64) ctx).run u =
      (.ok (), jumpState v (BitVec.add (BitVec.add ip 1#64) 4#64)
        (BitVec.add (BitVec.add (BitVec.add ip 1#64) 4#64) (disp.signExtend 64))) := by
  unfold X86.Instructions.JMP_RELBRd
  refine (specM_bind_run _ _ hfetch).trans ?_
  spec_bind_rfl
  simp only [hrex2, hlock, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) (BitVec.add ip 1#64) 4)) _ (s := v)
    (value := BitVec.add (BitVec.add ip 1#64) 4#64) rfl).trans ?_
  exact UserInstr.Branch.unconditional hw.machine hw.flat hw.cpl ctx
    (UserInstr.Branch.next ip 32) (disp.signExtend 64)
    (UserInstr.Branch.relative ip low disp (.inr rfl))

theorem jcc_rel8_armed (live : JobChannel.Startup.Window.Present) (i : Fin 16)
    (pc : Addr) (cc : BitVec 4) (disp : BitVec 8) :
    letI := userFetchModel live i
    ArmedEffect (σ := Uart.Bus) (fun s => s.RIP = pc)
      (codeRange pc (jccOpcode8 cc :: immBytes 8 disp)) (jccEffect pc 2 cc (disp.signExtend 64)) := by
  letI := userFetchModel live i
  letI : MemoryLayout Uart.Bus := userLayout live i
  rintro s h code rfl
  have hcode := code.bytesAt
  have hlow' := code.below (by simp) (by simp)
  have hf := MemoryModel.modelReady_fetchReady (s := s) h.model
  have hw := atFetch (show Ready inst live i s from h.model) 3
  have low := opcodeLow code (by simp)
  have small : s.RIP.toNat < 2^46 := Nat.lt_trans low (by decide)
  have hc : BytesAt (beforeFetch s) (beforeFetch s).RIP (jccOpcode8 cc :: immBytes 8 disp) :=
    hcode
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hfeatures (k : Nat) : DecoderFeatures (afterFetches (beforeFetch s) k) :=
    DecoderFeatures.of_sameControls (s := s) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      h.features
  have f1 : (Mem_Fetch s.RIP 8).run (afterFetches (beforeFetch s) 1) =
      (.ok (jccOpcode8 cc).toBitVec, afterFetches (beforeFetch s) 2) := by
    have := memFetch_run_of_bytesAt (beforeFetch s) 1 hf hc hlow' 0 (by simp) (by simp)
    rwa [show BitVec.add (beforeFetch s).RIP (BitVec.ofNat 64 0) = (beforeFetch s).RIP
      from BitVec.add_zero _] at this
  have f2 : (Mem_Fetch (BitVec.add s.RIP 1#64) 8).run (afterFetches (beforeFetch s) 2) =
      (.ok disp, afterFetches (beforeFetch s) 3) :=
    memFetch_run_of_bytesAt_imm (beforeFetch s) 2 hf hc hlow' 8 (by decide) disp 1
      (immBytes_getElem?_append [jccOpcode8 cc] disp) (by simp) (by decide)
  have hdecode := decodeLegacy0_run_of_jccOpcode8 _ _ _ (legacyContext s.DS) rfl _ (jccOpcode8_mem cc) f1
    (hmode 2)
  rw [decodeLegacy0Opcode70_run_of_jcc _ _ _ _ (hmode 2) (hfeatures 2)] at hdecode
  rw [jcc_rel8_run _ _ _ _ _ disp rfl rfl f2 hw small,
    jccOpcode8_cc, add_ofNat_add] at hdecode
  have hold := Lib.X86Proofs.branchEffect_holds h 2 (condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS))
    (BitVec.add s.RIP 2#64) (BitVec.add (BitVec.add s.RIP 2#64) (disp.signExtend 64))
  refine ⟨_,?_,armed_of_fixedPart h hold.agrees.rest
    (afterStep_branchState_external _ _ _ _ _),hold⟩
  apply eq_of_finishDecoded (fun t : BusCpu => some (StepResult.next (finishStep t)))
  · first | exact h.ready.repeatClear | (simp only [branchState]; split <;> exact h.ready.repeatClear)
  exact IRQ.Library.X86Proofs.step_none_legacy0 s _ h _ (immBytes 8 disp) (jccOpcode8_legacyOpcode cc)
    hcode hlow' hdecode
    ((hmode 3).of_cs_lma_eq (branchState_CS _ _ _ _) (by rw [branchState_IA32_EFER]))

theorem jcc_rel32_armed (live : JobChannel.Startup.Window.Present) (i : Fin 16)
    (pc : Addr) (cc : BitVec 4) (disp : BitVec 32) :
    letI := userFetchModel live i
    ArmedEffect (σ := Uart.Bus) (fun s => s.RIP = pc)
      (codeRange pc (0x0F :: jccOpcode32 cc :: immBytes 32 disp)) (jccEffect pc 6 cc (disp.signExtend 64)) := by
  letI := userFetchModel live i
  letI : MemoryLayout Uart.Bus := userLayout live i
  rintro s h code rfl
  have hcode := code.bytesAt
  have hlow' := code.below (by simp) (by simp)
  have hf := MemoryModel.modelReady_fetchReady (s := s) h.model
  have hw := atFetch (show Ready inst live i s from h.model) 7
  have low := opcodeLow code (by simp)
  have small : (BitVec.add s.RIP 1#64).toNat < 2^46 := by
    change (s.RIP.toNat + 1) % 2^64 < 2^46
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  have hc : BytesAt (beforeFetch s) (beforeFetch s).RIP
      (0x0F :: jccOpcode32 cc :: immBytes 32 disp) := hcode
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hfeatures (k : Nat) : DecoderFeatures (afterFetches (beforeFetch s) k) :=
    DecoderFeatures.of_sameControls (s := s) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      h.features
  have f2 : (Mem_Fetch (BitVec.add s.RIP 1#64) 8).run (afterFetches (beforeFetch s) 2) =
      (.ok (jccOpcode32 cc).toBitVec, afterFetches (beforeFetch s) 3) :=
    memFetch_run_of_bytesAt (beforeFetch s) 2 hf hc hlow' 1 (by simp) (by simp)
  have f3 : (Mem_Fetch (BitVec.add (BitVec.add s.RIP 1#64) 1#64) 32).run
      (afterFetches (beforeFetch s) 3) = (.ok disp, afterFetches (beforeFetch s) 7) := by
    rw [show BitVec.add (BitVec.add s.RIP 1#64) 1#64 = BitVec.add s.RIP 2#64 from
      BitVec.add_assoc s.RIP 1#64 1#64]
    exact memFetch_run_of_bytesAt_imm (beforeFetch s) 3 hf hc hlow' 32 (by decide) disp 2
      (immBytes_getElem?_append [0x0F, jccOpcode32 cc] disp) (by simp) (by decide)
  have hdecode := decodeLegacy1_run_of_jccOpcode32 _ _ _ (legacyContext s.DS) rfl (hmode 3) _
    (jccOpcode32_mem cc) f2
  rw [decodeLegacy1Opcode80_run_of_jcc _ _ _ _ (hmode 3) (hfeatures 3)] at hdecode
  have hip : BitVec.add (BitVec.add (BitVec.add s.RIP 1#64) 1#64) 4#64 = BitVec.add s.RIP 6#64 :=
    (congrArg (BitVec.add · 4#64) (add_ofNat_add s.RIP 1 1)).trans (add_ofNat_add s.RIP 2 4)
  rw [jcc_rel32_run _ _ _ _ _ disp rfl rfl f3 hw small,
    jccOpcode32_cc, hip] at hdecode
  have hold := Lib.X86Proofs.branchEffect_holds h 6 (condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS))
    (BitVec.add s.RIP 6#64) (BitVec.add (BitVec.add s.RIP 6#64) (disp.signExtend 64))
  refine ⟨_,?_,armed_of_fixedPart h hold.agrees.rest
    (afterStep_branchState_external _ _ _ _ _),hold⟩
  apply eq_of_finishDecoded (fun t : BusCpu => some (StepResult.next (finishStep t)))
  · first | exact h.ready.repeatClear | (simp only [branchState]; split <;> exact h.ready.repeatClear)
  exact IRQ.Library.X86Proofs.step_none_legacy1 s _ h _ (immBytes 32 disp) (jccOpcode32_ne cc)
    hcode hlow' hdecode
    ((hmode 7).of_cs_lma_eq (branchState_CS _ _ _ _) (by rw [branchState_IA32_EFER]))

theorem jmp_rel8_armed (live : JobChannel.Startup.Window.Present) (i : Fin 16)
    (pc : Addr) (disp : BitVec 8) :
    letI := userFetchModel live i
    ArmedEffect (σ := Uart.Bus) (fun s => s.RIP = pc)
      (codeRange pc (0xEB :: immBytes 8 disp)) (fun _ => jmpEffect pc 2 (disp.signExtend 64)) := by
  letI := userFetchModel live i
  letI : MemoryLayout Uart.Bus := userLayout live i
  rintro s h code rfl
  have hcode := code.bytesAt
  have hlow' := code.below (by simp) (by simp)
  have hf := MemoryModel.modelReady_fetchReady (s := s) h.model
  have hw := atFetch (show Ready inst live i s from h.model) 3
  have low := opcodeLow code (by simp)
  have small : s.RIP.toNat < 2^46 := Nat.lt_trans low (by decide)
  have hc : BytesAt (beforeFetch s) (beforeFetch s).RIP (0xEB :: immBytes 8 disp) := hcode
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hfeatures (k : Nat) : DecoderFeatures (afterFetches (beforeFetch s) k) :=
    DecoderFeatures.of_sameControls (s := s) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      h.features
  have f1 : (Mem_Fetch s.RIP 8).run (afterFetches (beforeFetch s) 1) =
      (.ok 0xEB, afterFetches (beforeFetch s) 2) := by
    have := memFetch_run_of_bytesAt (beforeFetch s) 1 hf hc hlow' 0 (by simp) (by simp)
    rwa [show BitVec.add (beforeFetch s).RIP (BitVec.ofNat 64 0) = (beforeFetch s).RIP
      from BitVec.add_zero _] at this
  have f2 : (Mem_Fetch (BitVec.add s.RIP 1#64) 8).run (afterFetches (beforeFetch s) 2) =
      (.ok disp, afterFetches (beforeFetch s) 3) :=
    memFetch_run_of_bytesAt_imm (beforeFetch s) 2 hf hc hlow' 8 (by decide) disp 1
      (immBytes_getElem?_append [0xEB] disp) (by simp) (by decide)
  have hdecode := decodeLegacy0_run_of_opcodeEB _ _ _ (legacyContext s.DS) rfl f1 (hmode 2)
  rw [decodeLegacy0OpcodeEB_run_of_jmp _ _ _ (hmode 2) (hfeatures 2)] at hdecode
  rw [jmp_rel8_run _ _ _ _ disp rfl rfl f2 hw small,
    add_ofNat_add] at hdecode
  have hold := Lib.X86Proofs.branchEffect_holds h 2 true
    (BitVec.add s.RIP 2#64) (BitVec.add (BitVec.add s.RIP 2#64) (disp.signExtend 64))
  refine ⟨_,?_,armed_of_fixedPart h hold.agrees.rest
    (afterStep_branchState_external _ _ _ _ _),hold⟩
  apply eq_of_finishDecoded (fun t : BusCpu => some (StepResult.next (finishStep t)))
  · first | exact h.ready.repeatClear | (simp only [branchState]; split <;> exact h.ready.repeatClear)
  exact IRQ.Library.X86Proofs.step_none_legacy0 s _ h _ (immBytes 8 disp)
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) hcode hlow' hdecode
    ((hmode 3).of_cs_lma_eq rfl rfl)

theorem jmp_rel32_armed (live : JobChannel.Startup.Window.Present) (i : Fin 16)
    (pc : Addr) (disp : BitVec 32) :
    letI := userFetchModel live i
    ArmedEffect (σ := Uart.Bus) (fun s => s.RIP = pc)
      (codeRange pc (0xE9 :: immBytes 32 disp)) (fun _ => jmpEffect pc 5 (disp.signExtend 64)) := by
  letI := userFetchModel live i
  letI : MemoryLayout Uart.Bus := userLayout live i
  rintro s h code rfl
  have hcode := code.bytesAt
  have hlow' := code.below (by simp) (by simp)
  have hf := MemoryModel.modelReady_fetchReady (s := s) h.model
  have hw := atFetch (show Ready inst live i s from h.model) 6
  have low := opcodeLow code (by simp)
  have small : s.RIP.toNat < 2^46 := Nat.lt_trans low (by decide)
  have hc : BytesAt (beforeFetch s) (beforeFetch s).RIP (0xE9 :: immBytes 32 disp) := hcode
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hfeatures (k : Nat) : DecoderFeatures (afterFetches (beforeFetch s) k) :=
    DecoderFeatures.of_sameControls (s := s) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      h.features
  have f1 : (Mem_Fetch s.RIP 8).run (afterFetches (beforeFetch s) 1) =
      (.ok 0xE9, afterFetches (beforeFetch s) 2) := by
    have := memFetch_run_of_bytesAt (beforeFetch s) 1 hf hc hlow' 0 (by simp) (by simp)
    rwa [show BitVec.add (beforeFetch s).RIP (BitVec.ofNat 64 0) = (beforeFetch s).RIP
      from BitVec.add_zero _] at this
  have f2 : (Mem_Fetch (BitVec.add s.RIP 1#64) 32).run (afterFetches (beforeFetch s) 2) =
      (.ok disp, afterFetches (beforeFetch s) 6) :=
    memFetch_run_of_bytesAt_imm (beforeFetch s) 2 hf hc hlow' 32 (by decide) disp 1
      (immBytes_getElem?_append [0xE9] disp) (by simp) (by decide)
  have hdecode := decodeLegacy0_run_of_opcodeE9 _ _ _ (legacyContext s.DS) rfl f1 (hmode 2)
  rw [decodeLegacy0OpcodeE9_run_of_jmp _ _ _ (hmode 2) (hfeatures 2)] at hdecode
  rw [jmp_rel32_run _ _ _ _ disp rfl rfl f2 hw small,
    add_ofNat_add] at hdecode
  have hold := Lib.X86Proofs.branchEffect_holds h 5 true
    (BitVec.add s.RIP 5#64) (BitVec.add (BitVec.add s.RIP 5#64) (disp.signExtend 64))
  refine ⟨_,?_,armed_of_fixedPart h hold.agrees.rest
    (afterStep_branchState_external _ _ _ _ _),hold⟩
  apply eq_of_finishDecoded (fun t : BusCpu => some (StepResult.next (finishStep t)))
  · first | exact h.ready.repeatClear | (simp only [branchState]; split <;> exact h.ready.repeatClear)
  exact IRQ.Library.X86Proofs.step_none_legacy0 s _ h _ (immBytes 32 disp)
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) hcode hlow' hdecode
    ((hmode 6).of_cs_lma_eq rfl rfl)

end Kernel.Proofs.Direct.UserStepBus
