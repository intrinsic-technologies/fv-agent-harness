import X86Proofs.Core.BvKernel.Tactic
import X86Proofs.Core.Fpu
import X86Proofs.Core.Lanes
import X86Proofs.Instructions.Call.Step
import X86Proofs.Instructions.Mov.Step
import X86Proofs.Instructions.Or.Generated.RR.Step
import X86Proofs.Instructions.Shl.Generated.R.Step
import X86Proofs.Instructions.Shr.Generated.R.Step
import X86Proofs.Instructions.Xor.Generated.RR.Step
import X86Proofs.Refine.Lemma.Store
import X86Proofs.Step.Escape
import Harness.Proofs.BusMemory
import Harness.Spec.Startup
import Harness.Proofs.FamilyChoice

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore false
namespace JobChannel.HTTPS.Agent.Low.SchedVendor
open Kernel.Spec
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs Kernel.Spec.Platform
def fpBytes (restore : Bool) : List UInt8 :=
  [0x48, 0x0f, 0xae, if restore then 0x0f else 0x07]

noncomputable def fpTransfer [Bindings] (restore : Bool) (s : Cpu) : Runtime.SpecM X86.Exception Cpu Unit :=
  if restore then Instructions.Operations.FXRSTOR true (nullDataSegment s.DS) s.GPR[7] 64
  else Instructions.Operations.FXSAVE true (nullDataSegment s.DS) s.GPR[7] 64

def transferInput (s : Cpu) (length : Nat) : Cpu :=
  withNextIP (afterFetches (beforeFetch s) (length + 1)) (BitVec.add s.RIP (BitVec.ofNat 64 length))

private theorem fxDecode [Bindings] (s t : Cpu) (ip : BitVec 64)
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

private theorem fxForm [Bindings] (s : Cpu) (ip : BitVec 64) (restore : Bool)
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
  have he : (X86.CR0.EM : X86.Runtime.SpecM X86.Exception Cpu _).run s = (.ok 0#1, s) := by
    change (Except.ok (s.CR0.extractLsb' 2 1), s) = _; rw [hem]
  have ht : (X86.CR0.TS : X86.Runtime.SpecM X86.Exception Cpu _).run s = (.ok 0#1, s) := by
    change (Except.ok (s.CR0.extractLsb' 3 1), s) = _; rw [hts]
  cases restore <;> dsimp only [Bool.false_eq_true, ↓reduceIte]
  · have hsr : (CPUID_FXSR : X86.Runtime.SpecM X86.Exception Cpu Bool).run s = (.ok true, s) :=
      readCPUIDFeature_run (hfx rfl)
    unfold Instructions.FXSAVE64_MEMmfpxenv
    spec_run [Effective_Address => hea, Handle_RIP_Relative_Address => hr,
      CPUID_FXSR => hsr, X86.CR0.EM => he, X86.CR0.TS => ht]
  · have hen : FP87.Is_Enabled.run s = (.ok true, s) := by
      unfold FP87.Is_Enabled
      spec_run [X86.CR0.EM => he, X86.CR0.TS => ht]
    unfold Instructions.FXRSTOR64_MEMmfpxenv
    spec_run [Effective_Address => hea, Handle_RIP_Relative_Address => hr, FP87.Is_Enabled => hen]

theorem ctx_fp_fetch [Bindings] [m : MemoryModel Uart.Bus] (rip0 : BitVec 64) (s : Cpu)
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

theorem ctx_fp_step_of_transfer [Bindings] [m : MemoryModel Uart.Bus] (rip0 : BitVec 64) (s t : Cpu)
    (restore : Bool) (entry : s.RIP = rip0) (h : ReadyToStep s)
    (hem : s.CR0.extractLsb' 2 1 = 0#1) (hts : s.CR0.extractLsb' 3 1 = 0#1)
    (hfx : restore = false → Prelude.ReportsCPUFeature Bindings.processor s CPUID_FXSR_Encoding true)
    (code : BytesAt s rip0 (fpBytes restore)) (limit : rip0.toNat + 4 ≤ m.limit)
    (transfer : (fpTransfer restore s).run (transferInput s 4) = (.ok (), t)) (hm : In64BitMode t) :
    X86.Machine.step s = some (.next (finishStep (finishDecoded false t))) := by
  apply step_of_fetchAndExecute s (finishDecoded false t) h.readyToStepCore _ (hm.of_cs_lma_eq rfl rfl)
  rw [ctx_fp_fetch rip0 s restore entry h hem hts hfx code limit]
  exact completeDecoded_run_ok false _ (partialSpecM_liftTotal_run _ transfer)

def afterWriteCr3 (s : Cpu) : Cpu :=
  finishStep (finishDecoded false { transferInput s 3 with CR3 := BitVec.and s.GPR[7] (BitVec.not 0xfe7#64) })

theorem wideCr3Valid_run [Bindings] (s : Cpu) (src : BitVec 64) (n : Nat)
    (maxPA : Bindings.processor.config.Max_Physical_Address = (n : Int)) (ge : 32 ≤ n)
    (le : n ≤ 52)
    (lam : ∃ bit, Prelude.ReportsCPUFeature Bindings.processor s CPUID_LAM_Encoding bit)
    (hsrc : src.toNat < 2 ^ 32) :
    (Is_CR3_Value_Valid src : X86.Runtime.SpecM X86.Exception Cpu Bool).run s =
      (.ok true, s) := by
  obtain ⟨bit, hr⟩ := lam
  have hl : CPUID_LAM s = (.ok bit, s) := by unfold CPUID_LAM; exact readCPUIDFeature_run hr
  have mx : (Config.Read.Max_Physical_Address (exception := X86.Exception)) =
      Except.ok (n : Int) := by
    unfold Config.Read.Max_Physical_Address
    rw [show (Config.Value.Max_Physical_Address.value : Int) = (n : Int) from maxPA]
    have r : Runtime.inRange (n : Int) 32 52 = true := by
      simp only [Runtime.inRange, Bool.and_eq_true, decide_eq_true_eq]; omega
    simp only [Config.Check.Max_Physical_Address, Runtime.assert, r]
    rfl
  have d : src.toNat / 2 ^ n = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hsrc
    (Nat.pow_le_pow_right (by decide) ge))
  have d63 : src.toNat / 2 ^ 63 = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hsrc
    (Nat.pow_le_pow_right (by decide) (by decide)))
  unfold Is_CR3_Value_Valid
  have a52 : decide ((n : Int) ≤ 61) = true := by simp; omega
  have a64 : decide ((n : Int) ≤ 64) = true := by simp; omega
  have v61 : Runtime.BitSlice.validInclusive src 60 (n : Int) = true := by
    simp [Runtime.BitSlice.validInclusive, Runtime.BitSlice.size]; omega
  have v64 : Runtime.BitSlice.validInclusive src 63 (n : Int) = true := by
    simp [Runtime.BitSlice.validInclusive, Runtime.BitSlice.size]; omega
  have pos61 : (0 : Int) ≤ 61 + -(n : Int) := by omega
  have pos64 : (0 : Int) ≤ 64 + -(n : Int) := by omega
  have z : ∀ (k m : Nat) (hc : m = k), BitVec.cast hc (src.extractLsb' n m) = 0#k := by
    intro k m hc
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, d]
  have b63 : src.extractLsb' 63 1 = 0#1 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, d63]
  cases bit <;>
  simp [hl, mx, Runtime.requireSliceInclusive, a52, a64, v61, v64, Runtime.assert,
    Std.Bits.Is_Zero, Std.Bits.Zero,
    liftM, monadLift, MonadLift.monadLift, bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind,
    ExceptT.bindCont, pure, ExceptT.pure, StateT.pure, Except.pure, pos61, pos64, z, b63,
    Runtime.zeroBits, Except.bind, Except.mapError, x86_runtime] <;> rfl

private theorem wideDecodeLegacy1_run_of_opcode22 [Bindings] {σ : Type} [PhysicalMemory σ]
    [Translate_Linear_To_Physical.Semantics σ]
    (s u : X86.State σ) (ip : BitVec 64) (context : Instruction_Context)
    (hrex2 : context.rex2_prefix_present = false) (hmode : In64BitMode u)
    (hfetch : (Mem_Fetch ip 8).run s = (.ok 0x22#8, u)) :
    (Decode_Legacy_1 ip context).run s = some ((Decode_Legacy_1_Opcode_22 ip context).run u) := by
  unfold Decode_Legacy_1
  rw [ite_eq_right (fun h => Bool.false_ne_true (hrex2.symm.trans h))]
  rw [partialSpecM_liftTotal_bind_run _ _ hfetch]
  rw [partialSpecM_liftTotal_bind_run _ _ hmode]
  rfl

private theorem wideDecodeLegacy1Opcode22_run [Bindings] {σ : Type} [PhysicalMemory σ]
    [Translate_Linear_To_Physical.Semantics σ]
    (s t : X86.State σ) (ip : BitVec 64) (context : Instruction_Context) (modrm : BitVec 8)
    (hmode : In64BitMode t)
    (hfetch : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok modrm, t)) :
    (Decode_Legacy_1_Opcode_22 ip context).run s =
      (X86.Instructions.MOV_CR_CR_GPR64 (BitVec.add ip 2#64) context
        (modrm.extractLsb' 3 3) (modrm.extractLsb' 0 3)).run t := by
  unfold Decode_Legacy_1_Opcode_22
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _ (s := s) (t := s)
    (value := BitVec.add ip 1#64) rfl).trans ?_
  rw [specM_bind_run _ _ hfetch]
  rw [specM_bind_run _ _ hmode]
  have hsel : Select_Legacy_1_Opcode_22 context true modrm = Except.ok 1 := by
    simp [Select_Legacy_1_Opcode_22, x86_runtime, pure, Except.pure]
  refine (specM_bind_run _ _ (s := t) (t := t) (value := 1) (by rw [hsel]; rfl)).trans ?_
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 2)) _ (s := t) rfl).trans ?_
  exact specM_bind_pure_unit_run _ t

theorem wide_arch_write_cr3_step [Bindings] [m : MemoryModel Uart.Bus] (rip0 : BitVec 64)
    (s : Cpu) (entry : s.RIP = rip0) (h : ReadyToStep s) (hcpl : s.CPL = 0)
    (vmx : s.VMX_Operation_Mode = .Outside_VMX_Operation) (hpcide : s.CR4.PCIDE = 0#1)
    (maxPA : 32 ≤ Bindings.processor.config.Max_Physical_Address ∧
      Bindings.processor.config.Max_Physical_Address ≤ 52)
    (lam : ∃ bit, Prelude.ReportsCPUFeature Bindings.processor s CPUID_LAM_Encoding bit)
    (hvalid : s.GPR[7].toNat < 2 ^ 32)
    (code : BytesAt s rip0 [0x0f, 0x22, 0xdf]) (limit : rip0.toNat + 3 ≤ m.limit) :
    X86.Machine.step s = some (.next (afterWriteCr3 s)) := by
  subst rip0
  let u2 := afterFetches (beforeFetch s) 2
  let u3 := afterFetches (beforeFetch s) 3
  let u4 := afterFetches (beforeFetch s) 4
  have f (k i : Nat) (hi : i < 3) := memFetch_run_of_bytesAt (beforeFetch s) k h.fetchReady
    (bytes := [0x0f,0x22,0xdf]) code limit i hi (by omega)
  have hmode3 : In64BitMode u3 := in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hmode4 : In64BitMode u4 := in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  let ip := BitVec.add s.RIP 1#64
  have hdisp := wideDecodeLegacy1_run_of_opcode22 u2 u3 ip (legacyContext s.DS) rfl hmode3
    (f 2 1 (by decide))
  have hdec22 := wideDecodeLegacy1Opcode22_run u3 u4 ip (legacyContext s.DS) 0xdf#8 hmode4
    (by rw [show BitVec.add ip 1#64 = BitVec.add s.RIP 2#64 from BitVec.add_assoc s.RIP 1#64 1#64]
        exact f 3 2 (by decide))
  rw [show BitVec.add ip 2#64 = BitVec.add s.RIP 3#64 from BitVec.add_assoc s.RIP 1#64 2#64] at hdec22
  let rm := 7#3
  let src := s.GPR[7]
  let uNext := transferInput s 3
  obtain ⟨n, hn, ge, le⟩ := Harness.Proofs.KernelSupport.KernelRamModel.wideWidth maxPA
  have hcr3valid : (Is_CR3_Value_Valid src).run uNext = (.ok true, uNext) :=
    wideCr3Valid_run uNext src n hn ge le
      (lam.imp fun _ => reportsCPUFeature_of_sameControls (s := s) (t := uNext)
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hvalid
  have hreadgpr := readGPR64_run u4 7#5 hmode4
  have hpcide' : (X86.CR4.PCIDE (σ := Uart.Bus)).run uNext = (.ok 0#1, uNext) := by
    change (Except.ok (BitVec.extractLsb' 17 1 s.CR4), _) = _
    rw [show BitVec.extractLsb' 17 1 s.CR4 = 0#1 from hpcide]
  have hmov_eval :
      (X86.Instructions.MOV_CR_CR_GPR64 (BitVec.add s.RIP 3#64) (legacyContext s.DS) 3#3 rm).run u4 =
      (.ok (), { uNext with CR3 := BitVec.and src (BitVec.not 0x0000000000000FE7#64) }) := by
    have hmov_to_cr : (X86.Instructions.Operations.MOV_to_CR 64 src 3).run uNext = (.ok src, uNext) := by
      unfold X86.Instructions.Operations.MOV_to_CR
      spec_run [Serialize_Instructions => rfl]
      rw [show (uNext.VMX_Operation_Mode == VMX_Operation_Type.VMX_Non_Root) = false by
        change (s.VMX_Operation_Mode == VMX_Operation_Type.VMX_Non_Root) = false; rw [vmx]; rfl]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [specM_bind_run _ _ hpcide']
      have hof : BitVec.ofNat (Int.toNat 64) src.toNat = src :=
        BitVec.eq_of_toNat_eq (by simp)
      simp only [BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, hof]
      spec_run [Is_CR3_Value_Valid => hcr3valid]
    have hwrite_cr : (Write_CR (X86.Runtime.concatBits (leftSize := 2) (rightSize := 3)
        (X86.Runtime.concatBits (leftSize := 1) (rightSize := 1) 0#1 0#1) 3#3) src).run uNext =
        (.ok (), { uNext with CR3 := BitVec.and src (BitVec.not 0x0000000000000FE7#64) }) := by
      unfold Write_CR
      spec_run [X86.CR4.PCIDE => hpcide']
      rw [show (uNext.IA32_EFER.LMA == 1) = true by
        change (s.IA32_EFER.LMA == 1) = true; rw [h.cpu.efer.lma]; rfl]
      simp only [HOr.hOr, OrOp.or, strictOr, Bool.true_or, ↓reduceIte]
      rfl
    unfold X86.Instructions.MOV_CR_CR_GPR64
    spec_run [Read_GPR => hreadgpr]
    rw [show (u4.CPL != 0) = false by change (s.CPL != 0) = false; rw [hcpl]; rfl]
    simp only [Bool.false_eq_true, ↓reduceIte]
    spec_run [X86.Instructions.Operations.MOV_to_CR => hmov_to_cr, Write_CR => hwrite_cr]
  change _ = (Instructions.MOV_CR_CR_GPR64 (BitVec.add s.RIP 3#64) (legacyContext s.DS) 3#3 rm).run u4 at hdec22
  rw [hmov_eval] at hdec22
  rw [hdec22] at hdisp
  exact step_scan_legacy1 s _ h [] 0x22 [0xdf] (by simp) (by decide) (by decide) code limit hdisp
    (hmode4.of_cs_lma_eq rfl rfl)

def retEntry (t : Cpu) : Cpu := finishStep (finishDecoded false t)

private theorem decodeLegacy1_run_of_opcode30 [Bindings] {σ : Type} [PhysicalMemory σ]
    [Translate_Linear_To_Physical.Semantics σ]
    (s u : X86.State σ) (ip : BitVec 64) (context : Instruction_Context)
    (hrex2 : context.rex2_prefix_present = false) (hmode : In64BitMode u)
    (hfetch : (Mem_Fetch ip 8).run s = (.ok 0x30#8, u)) :
    (Decode_Legacy_1 ip context).run s = some ((Decode_Legacy_1_Opcode_30 ip context).run u) := by
  unfold Decode_Legacy_1
  rw [ite_eq_right (fun h => Bool.false_ne_true (hrex2.symm.trans h))]
  rw [partialSpecM_liftTotal_bind_run _ _ hfetch]
  rw [partialSpecM_liftTotal_bind_run _ _ hmode]
  rfl

private theorem decodeLegacy1Opcode30_run_of_wrmsr [Bindings] {σ : Type} [PhysicalMemory σ]
    (s : X86.State σ) (ip : BitVec 64) (context : Instruction_Context) (hmode : In64BitMode s) :
    (Decode_Legacy_1_Opcode_30 ip context).run s =
      (X86.Instructions.WRMSR (BitVec.add ip 1#64) context).run s := by
  unfold Decode_Legacy_1_Opcode_30
  rw [specM_bind_run _ _ hmode]
  have hz : (Std.Bits.Zero 8 : X86.Runtime.SpecM X86.Exception (X86.State σ) (BitVec 8)).run s =
      (.ok 0#8, s) := rfl
  rw [specM_bind_run _ _ hz]
  have hsel : Select_Legacy_1_Opcode_30 context true 0#8 = Except.ok 1 := by
    simp [Select_Legacy_1_Opcode_30, x86_runtime, pure, Except.pure]
  refine (specM_bind_run _ _ (s := s) (t := s) (value := 1) (by rw [hsel]; rfl)).trans ?_
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _ (s := s) rfl).trans ?_
  exact specM_bind_pure_unit_run _ s

def segmentMsrIndex (gs : Bool) : BitVec 32 := if gs then 0xc0000101 else 0xc0000100

def installSegment (gs : Bool) (s : Cpu) (seg : Segment) : Cpu :=
  if gs then {s with GS := seg} else {s with FS := seg}

structure BaseMSRHooks [Bindings] (gs : Bool) (s : Cpu) (v : BitVec 64) (fs : Segment) : Prop where
  allowed : (Other_MSR_Write_Allowed (segmentMsrIndex gs).toNat v).run s = (.ok true,s)
  behavior : (Other_MSR_Write_Behavior (segmentMsrIndex gs).toNat v).run s = (.ok v,s)
  commit : (Other_MSR_Commit (segmentMsrIndex gs).toNat v).run s = (.ok (),installSegment gs s fs)

def msrValue (s : Cpu) : BitVec 64 :=
  Runtime.concatBits (leftSize := 32) (rightSize := 32) (s.GPR[2].extractLsb' 0 32) (s.GPR[0].extractLsb' 0 32)

private theorem kernelMode (b : Cpu) (pe : b.CR0.extractLsb' 0 1 = 1#1) (lma : b.IA32_EFER.LMA = 1#1) :
    Current_Mode.run b = (.ok .IA32e_Mode,b) := by
  unfold Current_Mode
  have pe' : (X86.CR0.PE : Runtime.SpecM X86.Exception Cpu _).run b = (.ok 1#1,b) := by
    rw [cr0PE_run]; exact congrArg (fun v => (Except.ok v,b)) pe
  rw [specM_bind_run _ _ pe']
  simp only [BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  rw [specM_bind_run (get : Runtime.SpecM X86.Exception Cpu Cpu) _ rfl]
  simp [show b.IA32_EFER.LMA = 1#1 from lma]

theorem wrmsr_segment_step [Bindings] [m : MemoryModel Uart.Bus] (gs : Bool) (rip0 : BitVec 64) (s : Cpu)
    (entry : s.RIP = rip0) (h : ReadyToStep s) (ring : s.CPL = 0)
    (pe : s.CR0.extractLsb' 0 1 = 1#1) (vmx : s.VMX_Operation_Mode = .Outside_VMX_Operation)
    (idx : s.GPR[1].extractLsb' 0 32 = segmentMsrIndex gs) (fs : Segment)
    (hooks : BaseMSRHooks gs (transferInput s 2) (msrValue s) fs)
    (code : BytesAt s rip0 [0x0f,0x30]) (limit : rip0.toNat + 2 ≤ m.limit) :
    X86.Machine.step s = some (.next (retEntry (installSegment gs (transferInput s 2) fs))) := by
  subst rip0
  let a := afterFetches (beforeFetch s) 2
  let b := afterFetches (beforeFetch s) 3
  let u := transferInput s 2
  let ip := BitVec.add s.RIP 1#64
  have hm : In64BitMode b := in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have fetch := memFetch_run_of_bytesAt (beforeFetch s) 2 h.fetchReady (bytes := [0x0f,0x30]) code limit 1 (by decide) (by decide)
  have dec := decodeLegacy1_run_of_opcode30 a b ip (legacyContext s.DS) rfl hm fetch
  have form := decodeLegacy1Opcode30_run_of_wrmsr b ip (legacyContext s.DS) hm
  rw [show BitVec.add ip 1#64 = BitVec.add s.RIP 2#64 from BitVec.add_assoc s.RIP 1#64 1#64] at form
  have mode := kernelMode b pe h.cpu.efer.lma
  have notMem : Emulate_Memory.Is_MSR_Address (segmentMsrIndex gs).toNat = Except.ok false := by cases gs <;> rfl
  have allow : (Is_WRMSR_Allowed (segmentMsrIndex gs).toNat (msrValue s)).run u = (.ok true,u) := by
    unfold Is_WRMSR_Allowed
    spec_run [Emulate_Memory.Is_MSR_Address => notMem, Other_MSR_Write_Allowed => hooks.allowed]
  have beh : (WRMSR_Behavior (segmentMsrIndex gs).toNat (msrValue s)).run u = (.ok (msrValue s),u) := by
    unfold WRMSR_Behavior
    spec_run [Emulate_Memory.Is_MSR_Address => notMem, Other_MSR_Write_Behavior => hooks.behavior]
  have comm : (MSR_write (segmentMsrIndex gs).toNat (msrValue s)).run u = (.ok (),installSegment gs u fs) := by
    unfold MSR_write
    spec_run [Emulate_Memory.Is_MSR_Address => notMem, Other_MSR_Commit => hooks.commit]
  have ecx : (X86.Helpers.ECX : Runtime.SpecM X86.Exception Cpu _).run u = (.ok (segmentMsrIndex gs),u) :=
    congrArg (fun x => (Except.ok x,u)) idx
  have execute : (Instructions.WRMSR (BitVec.add s.RIP 2#64) (legacyContext s.DS)).run b = (.ok (),installSegment gs u fs) := by
    unfold Instructions.WRMSR
    spec_run_until [Current_Mode => mode]
    rw [show (b.CPL != 0) = false by rw [show b.CPL = 0 from ring]; rfl]
    simp only [HAnd.hAnd, AndOp.and, strictAnd, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    spec_bind_rfl
    unfold Instructions.Operations.WRMSR
    spec_run_until [Serialize_Instructions => rfl, X86.Helpers.ECX => ecx, X86.Helpers.EDX => rfl, X86.Helpers.EAX => rfl]
    rw [show (u.VMX_Operation_Mode == VMX_Operation_Type.VMX_Non_Root) = false by rw [show u.VMX_Operation_Mode = _ from vmx]; rfl]
    simp only [Bool.false_eq_true, ↓reduceIte]
    spec_run [Is_WRMSR_Allowed => allow, WRMSR_Behavior => beh, MSR_write => comm]
  rw [execute] at form
  rw [form] at dec
  exact step_scan_legacy1 s _ h [] 0x30 [] (by simp) (by decide) (by decide) code limit dec (by cases gs <;> exact hm.of_cs_lma_eq rfl rfl)
inductive DataSegment | ds | es | fs | gs

def DataSegment.field : DataSegment → Cpu → Segment
  | .ds, s => s.DS | .es, s => s.ES | .fs, s => s.FS | .gs, s => s.GS

def DataSegment.reg : DataSegment → BitVec 3 | .ds => 3 | .es => 0 | .fs => 4 | .gs => 5
def DataSegment.modRM : DataSegment → UInt8 | .ds => 0xd8 | .es => 0xc0 | .fs => 0xe0 | .gs => 0xe8
noncomputable def DataSegment.clear (d : DataSegment) (s : Cpu) : Cpu :=
  let seg := nullDataSegment (d.field s)
  match d with
  | .ds => {s with DS := seg} | .es => {s with ES := seg}
  | .fs => {s with FS := seg} | .gs => {s with GS := seg}

def IsDataDescriptor (seg : Segment) : Prop := seg.is_stack = some false ∧ seg.is_code = some false

private theorem loadNullData [Bindings] (s : Cpu) (seg : Segment) (flags : BitVec 64)
    (data : IsDataDescriptor seg) (mode : Current_Mode.run s = (.ok .IA32e_Mode,s)) :
    (Load_Data_Segment 0 seg flags false).run s = (.ok (nullDataSegment seg),s) := by
  unfold Load_Data_Segment
  rw [data.1,data.2]
  spec_run_until [Runtime.readInitialized => rfl, Runtime.assert => rfl, Current_Mode => mode]

private theorem clearData_run [Bindings] (d : DataSegment) (s : Cpu)
    (data : IsDataDescriptor (d.field s)) (mode : Current_Mode.run s = (.ok .IA32e_Mode,s)) :
    (Write_Segment d.reg 0).run s = (.ok (),d.clear s) := by
  have load := loadNullData s (d.field s) s.RFLAGS data mode
  cases d <;> unfold Write_Segment <;>
    (spec_run [Load_Data_Segment => load, X86.DS.assign => rfl, X86.ES.assign => rfl,
      X86.FS.assign => rfl, X86.GS.assign => rfl])

theorem clear_data_segment_step [Bindings] [m : MemoryModel Uart.Bus] (rip0 : BitVec 64)
    (s : Cpu) (entry : s.RIP = rip0) (h : ReadyToStep s) (d : DataSegment)
    (pe : s.CR0.extractLsb' 0 1 = 1#1) (ax : s.GPR[0].setWidth 16 = 0)
    (data : IsDataDescriptor (d.field s))
    (code : BytesAt s rip0 [0x8e,d.modRM]) (limit : rip0.toNat + 2 ≤ m.limit) :
    X86.Machine.step s = some (.next (retEntry (d.clear (transferInput s 2)))) := by
  subst rip0
  let a := afterFetches (beforeFetch s) 1
  let b := afterFetches (beforeFetch s) 2
  let c := afterFetches (beforeFetch s) 3
  let u := transferInput s 2
  let ctx := legacyContext s.DS
  have hm : In64BitMode c := in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have f1 := memFetch_run_of_bytesAt (beforeFetch s) 1 h.fetchReady (bytes := [0x8e,d.modRM]) code limit 0 (by simp) (by decide)
  have f2 := memFetch_run_of_bytesAt (beforeFetch s) 2 h.fetchReady (bytes := [0x8e,d.modRM]) code limit 1 (by simp) (by decide)
  change (Mem_Fetch (BitVec.add s.RIP 1#64) 8).run b = (.ok d.modRM.toBitVec,c) at f2
  change (Mem_Fetch (BitVec.add s.RIP 0#64) 8).run a = (.ok 0x8e#8,b) at f1
  rw [show BitVec.add s.RIP 0#64 = s.RIP from BitVec.add_zero _] at f1
  have top : (Decode_Legacy_0 s.RIP ctx).run a = some ((Decode_Legacy_0_Opcode_8E s.RIP ctx).run b) := by
    unfold Decode_Legacy_0
    rw [ite_eq_right (by change ¬ false = true; decide : ¬ ctx.rex2_prefix_present = true)]
    rw [partialSpecM_liftTotal_bind_run _ _ f1, partialSpecM_liftTotal_bind_run _ _ (hm.of_cs_lma_eq (t := b) rfl rfl)]
    rfl
  have dec : (Decode_Legacy_0_Opcode_8E s.RIP ctx).run b =
      (Instructions.MOV_SEG_GPR16 (BitVec.add s.RIP 2#64) ctx d.reg 0).run c := by
    unfold Decode_Legacy_0_Opcode_8E
    spec_bind_rfl!
    spec_bind_with f2
    spec_bind_with hm
    have sel : Select_Legacy_0_Opcode_8E ctx true d.modRM.toBitVec = .ok 1 := by cases d <;> rfl
    refine (specM_bind_run _ _ (s := c) (t := c) (value := 1) (by rw [sel]; rfl)).trans ?_
    refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) s.RIP 2)) _ (s := c) rfl).trans ?_
    cases d <;> exact specM_bind_pure_unit_run _ c
  have clear : (Write_Segment d.reg 0).run u = (.ok (),d.clear u) :=
    clearData_run d u (by cases d <;> exact data) (kernelMode u pe h.cpu.efer.lma)
  have gpr : (Read_GPR 0 16).run c = (.ok 0#16,c) := (readGPR16_run c 0 hm).trans (congrArg (fun x => (Except.ok x,c)) ax)
  have valid : Is_Valid_Segment_Index d.reg true = .ok true := by cases d <;> rfl
  have form : (Instructions.MOV_SEG_GPR16 (BitVec.add s.RIP 2#64) ctx d.reg 0).run c = (.ok (),d.clear u) := by
    unfold Instructions.MOV_SEG_GPR16
    spec_run [Read_GPR => gpr, Is_Valid_Segment_Index => valid,
      Instructions.Operations.MOV_to_SEG => (rfl : Instructions.Operations.MOV_to_SEG 16 0 = .ok 0), Write_Segment => clear]
  rw [form] at dec
  rw [dec] at top
  have step := step_none_legacy0 s _ h 0x8e [d.modRM] (legacyOpcode_of_check _ ⟨by decide,by decide⟩) code limit top
    (by cases d <;> exact hm.of_cs_lma_eq rfl rfl)
  exact step

end JobChannel.HTTPS.Agent.Low.SchedVendor
