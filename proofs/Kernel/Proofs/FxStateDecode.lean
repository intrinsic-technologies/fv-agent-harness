import Kernel.Proofs.Access
import X86Proofs.Instructions.Mov.Step
import X86Proofs.Step.Escape
import X86Proofs.Step.Address

namespace Kernel.Proofs.Direct.FxState

open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs
set_option maxHeartbeats 500000
set_option backward.isDefEq.lazyWhnfCore false
set_option autoImplicit false

variable {σ : Type} [PhysicalMemory σ] [translation : Translate_Linear_To_Physical.Semantics σ]

def fpBytes (restore : Bool) : List UInt8 :=
  [0x48, 0x0f, 0xae, if restore then 0x0f else 0x07]

noncomputable def fpTransfer [Bindings] (restore : Bool) (s : X86.State σ) : Runtime.SpecM X86.Exception (X86.State σ) Unit :=
  if restore then Instructions.Operations.FXRSTOR true (nullDataSegment s.DS) s.GPR[7] 64
  else Instructions.Operations.FXSAVE true (nullDataSegment s.DS) s.GPR[7] 64

def transferInput (s : X86.State σ) (length : Nat) : (X86.State σ) :=
  withNextIP (afterFetches (beforeFetch s) (length + 1)) (BitVec.add s.RIP (BitVec.ofNat 64 length))

private theorem fxDecode [Bindings] (s t : X86.State σ) (ip : BitVec 64)
    (seg : Segment) (restore : Bool) (hm : In64BitMode t) (hf : DecoderFeatures t)
    (hb : (Mem_Fetch (BitVec.add ip 1#64) 8).run s =
      (.ok (if restore then 15#8 else 7#8), t)) :
    let ctx := rexContext seg 0x48
    (Decode_Legacy_1_Opcode_AE ip ctx).run s =
      (if restore then Instructions.FXRSTOR64_MEMmfpxenv (BitVec.add ip 2#64) ctx 0 7
       else Instructions.FXSAVE64_MEMmfpxenv (BitVec.add ip 2#64) ctx 0 7).run t := by
  dsimp only
  cases restore <;> simp only [Bool.false_eq_true, ↓reduceIte] at hb ⊢
  · have hs : ∀ x y, Select_Legacy_1_Opcode_AE (rexContext seg 0x48) true x y 7#8 = .ok 10 := by
      intro x y; cases x <;> cases y <;> rfl
    unfold Decode_Legacy_1_Opcode_AE
    decode_modrm_form s t ip hb hm hf hs
  · have hs : ∀ x y, Select_Legacy_1_Opcode_AE (rexContext seg 0x48) true x y 15#8 = .ok 8 := by
      intro x y; cases x <;> cases y <;> rfl
    unfold Decode_Legacy_1_Opcode_AE
    decode_modrm_form s t ip hb hm hf hs

private theorem fxForm [Bindings] (s : X86.State σ) (ip : BitVec 64) (restore : Bool)
    (hm : In64BitMode s) (hem : s.CR0.extractLsb' 2 1 = 0#1)
    (hts : s.CR0.extractLsb' 3 1 = 0#1)
    (hfx : restore = false → Prelude.ReportsCPUFeature Bindings.processor s CPUID_FXSR_Encoding true) :
    let ctx := rexContext s.DS 0x48
    (if restore then Instructions.FXRSTOR64_MEMmfpxenv ip ctx 0 7
     else Instructions.FXSAVE64_MEMmfpxenv ip ctx 0 7).run s =
      (if restore then Instructions.Operations.FXRSTOR true (nullDataSegment s.DS) s.GPR[7] 64
       else Instructions.Operations.FXSAVE true (nullDataSegment s.DS) s.GPR[7] 64).run
        { s with Next_IP := ip } := by
  let ctx := rexContext s.DS 0x48
  have hea : (Effective_Address 64 ctx 0 7 1 ip).run s =
      (.ok (s.GPR[7], nullDataSegment s.DS, ip, false, false), s) := by
    have he := effectiveAddress_base_none_run s ctx ip 7 (by decide) (by decide) rfl rfl rfl hm
    change (Effective_Address 64 ctx 0 7 1 ip).run s =
      (.ok (BitVec.add (n := 64) s.GPR[7] 0#64, nullDataSegment s.DS, ip + 0#64, false, false), s) at he
    have hzero (v : BitVec 64) : BitVec.add v 0#64 = v := BitVec.add_zero v
    simpa only [BitVec.add_zero, hzero] using he
  have hr : Handle_RIP_Relative_Address 64 false s.GPR[7] ip = .ok s.GPR[7] :=
    handleRIPRelativeAddress64_run false _ _
  have he : (X86.CR0.EM : X86.Runtime.SpecM X86.Exception (X86.State σ) _).run s = (.ok 0#1, s) := by
    change (Except.ok (s.CR0.extractLsb' 2 1), s) = _; rw [hem]
  have ht : (X86.CR0.TS : X86.Runtime.SpecM X86.Exception (X86.State σ) _).run s = (.ok 0#1, s) := by
    change (Except.ok (s.CR0.extractLsb' 3 1), s) = _; rw [hts]
  cases restore <;> dsimp only [Bool.false_eq_true, ↓reduceIte]
  · have hsr : (CPUID_FXSR : X86.Runtime.SpecM X86.Exception (X86.State σ) Bool).run s = (.ok true, s) :=
      readCPUIDFeature_run (hfx rfl)
    unfold Instructions.FXSAVE64_MEMmfpxenv
    spec_run [Effective_Address => hea, Handle_RIP_Relative_Address => hr,
      CPUID_FXSR => hsr, X86.CR0.EM => he, X86.CR0.TS => ht]
  · have hen : FP87.Is_Enabled.run s = (.ok true, s) := by
      unfold FP87.Is_Enabled
      spec_run [X86.CR0.EM => he, X86.CR0.TS => ht]
    unfold Instructions.FXRSTOR64_MEMmfpxenv
    spec_run [Effective_Address => hea, Handle_RIP_Relative_Address => hr, FP87.Is_Enabled => hen]

variable [events : Handle_Vectored_Event.Semantics σ]

theorem ctx_fp_fetch [Bindings] [m : MemoryModel σ] (rip0 : BitVec 64) (s : X86.State σ)
    (restore : Bool) (entry : s.RIP = rip0) (h : ReadyToStep s)
    (hem : s.CR0.extractLsb' 2 1 = 0#1) (hts : s.CR0.extractLsb' 3 1 = 0#1)
    (hfx : restore = false → Prelude.ReportsCPUFeature Bindings.processor s CPUID_FXSR_Encoding true)
    (code : BytesAt s rip0 (fpBytes restore)) (limit : rip0.toNat + 4 ≤ m.limit) :
    Fetch_And_Execute.run (beforeFetch s) =
      (completeDecoded false (X86.Runtime.liftTotal (fpTransfer restore s))).run (transferInput s 4) := by
  subst rip0
  let b : UInt8 := if restore then 15 else 7
  let ip : BitVec 64 := BitVec.add s.RIP 2#64
  let u := beforeFetch s
  let ctx := rexContext s.DS 0x48
  have hrex : RexPrefix (0x48 : UInt8).toBitVec := by simp [RexPrefix]
  have hfe := fetchAndExecute_scan_legacy1 s h [0x48] 0xAE [b] (by simp [hrex.scanPrefix])
    (by decide) (by decide) code limit
  simp only [List.length_cons, List.length_nil, Nat.zero_add,
    scanContext_rex s.DS (PrefixSegments.ofState s) hrex] at hfe
  have hop := memFetch_run_of_bytesAt u 3 h.fetchReady (bytes := fpBytes restore) code limit
    2 (by simp [fpBytes]) (by decide)
  have hb := memFetch_run_of_bytesAt u 4 h.fetchReady (bytes := fpBytes restore) code limit
    3 (by simp [fpBytes]) (by decide)
  have hm (k : Nat) : In64BitMode (afterFetches u k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have sc : SameControls s (afterFetches u 5) := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have hd := decodeLegacy1_run_of_opcodeAE (afterFetches u 3) (afterFetches u 4) ip ctx rfl (hm 4) hop
  have hb' : (Mem_Fetch (BitVec.add ip 1#64) 8).run (afterFetches u 4) =
      (.ok (if restore then 15#8 else 7#8), afterFetches u 5) := by
    rw [show BitVec.add ip 1#64 = BitVec.add s.RIP 3#64 from BitVec.add_assoc s.RIP 2#64 1#64]
    cases restore <;> exact hb
  have hd' := fxDecode _ _ ip s.DS restore (hm 5) (DecoderFeatures.of_sameControls sc h.features) hb'
  have hf := fxForm (afterFetches u 5) (BitVec.add s.RIP 4#64) restore (hm 5) hem hts
    (fun hr => reportsCPUFeature_of_sameControls sc (hfx hr))
  rw [show BitVec.add ip 2#64 = BitVec.add s.RIP 4#64 from BitVec.add_assoc s.RIP 2#64 2#64] at hd'
  rw [hfe]
  apply completeDecoded_run_congr
  exact hd.trans (congrArg some (hd'.trans hf))

theorem ctx_fp_step_of_transfer [Bindings] [m : MemoryModel σ] (rip0 : BitVec 64) (s t : X86.State σ)
    (restore : Bool) (entry : s.RIP = rip0) (h : ReadyToStep s)
    (hem : s.CR0.extractLsb' 2 1 = 0#1) (hts : s.CR0.extractLsb' 3 1 = 0#1)
    (hfx : restore = false → Prelude.ReportsCPUFeature Bindings.processor s CPUID_FXSR_Encoding true)
    (code : BytesAt s rip0 (fpBytes restore)) (limit : rip0.toNat + 4 ≤ m.limit)
    (transfer : (fpTransfer restore s).run (transferInput s 4) = (.ok (), t)) (hm : In64BitMode t) :
    X86.Machine.step s translation events = some (.next (finishStep (finishDecoded false t))) := by
  apply step_of_fetchAndExecute s (finishDecoded false t) h.readyToStepCore _ (hm.of_cs_lma_eq rfl rfl)
  rw [ctx_fp_fetch rip0 s restore entry h hem hts hfx code limit]
  exact completeDecoded_run_ok false _ (partialSpecM_liftTotal_run _ transfer)

theorem save_code : Encoded 0x2074b0 (fpBytes false) := by decide +kernel
theorem restore_code : Encoded 0x2074c0 (fpBytes true) := by decide +kernel
theorem save_ret : Encoded 0x2074b4 [0xc3] := by decide +kernel
theorem restore_ret : Encoded 0x2074c4 [0xc3] := by decide +kernel

end Kernel.Proofs.Direct.FxState
