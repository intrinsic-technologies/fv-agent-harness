import Kernel.Proofs.ClockRead

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem active_slot (i : Fin 16) :
    c6iMetalLayout.activeSlotOfCR3 (c6iMetalLayout.slotPml4 i) = some i := by
  exact (by decide +kernel : ∀ j : Fin 16,
    c6iMetalLayout.activeSlotOfCR3 (c6iMetalLayout.slotPml4 j) = some j) i

def root : Option (Fin 16) → Addr
  | none => c6iMetalLayout.kernelPml4
  | some i => c6iMetalLayout.slotPml4 i

theorem active_root (i : Option (Fin 16)) :
    c6iMetalLayout.activeSlotOfCR3 (root i) = i := by
  cases i with
  | none => decide +kernel
  | some j => exact active_slot j

theorem root_bits (i : Option (Fin 16)) :
    (root i).toNat < 2^38 ∧ BitVec.and (root i) (BitVec.not 0xfe7#64) = root i := by
  cases i with
  | none => decide +kernel
  | some j =>
    exact (by decide +kernel : ∀ k : Fin 16,
      (root (some k)).toNat < 2^38 ∧
      BitVec.and (root (some k)) (BitVec.not 0xfe7#64) = root (some k)) j

theorem valid_root [inst : Bindings] (env : Walk.PlatformControls inst)
    (s : BusCpu) (x : Addr) (h : x.toNat < 2^38) :
    (Is_CR3_Value_Valid x).run s = (.ok true,s) := by
  have hw : Walk.Width inst := by
    obtain ⟨e,he,hp,_⟩ := env
    unfold Walk.Width
    rw [hp]
    exact ⟨he.1.2.1,he.1.2.2.1⟩
  have hz (lo n : Nat) (hl : 38 ≤ lo) : x.extractLsb' lo n = 0 := by
    apply BitVec.eq_of_toNat_eq
    have b := Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hl)
    simp [BitVec.extractLsb',Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt b]
  obtain ⟨lam,hlam⟩ := env.features s CPUID_LAM_Encoding
  have rl : CPUID_LAM.run s = (.ok lam,s) := readCPUIDFeature_run hlam
  unfold Is_CR3_Value_Valid
  rw [specM_bind_run _ _ rl]
  have w : 46 ≤ inst.processor.config.Max_Physical_Address ∧
      inst.processor.config.Max_Physical_Address ≤ 52 := hw
  cases lam <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc] <;>
    rw [specM_bind_run _ _ (Walk.max_read s hw)] <;>
    generalize inst.processor.config.Max_Physical_Address = n at w ⊢ <;>
    rcases Walk.width_cases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change (Except.ok ((x.extractLsb' 46 18 == 0#18)),s) = _
    rw [hz 46 _ (by decide)]; rfl
  · change (Except.ok ((x.extractLsb' 47 17 == 0#17)),s) = _
    rw [hz 47 _ (by decide)]; rfl
  · change (Except.ok ((x.extractLsb' 48 16 == 0#16)),s) = _
    rw [hz 48 _ (by decide)]; rfl
  · change (Except.ok ((x.extractLsb' 49 15 == 0#15)),s) = _
    rw [hz 49 _ (by decide)]; rfl
  · change (Except.ok ((x.extractLsb' 50 14 == 0#14)),s) = _
    rw [hz 50 _ (by decide)]; rfl
  · change (Except.ok ((x.extractLsb' 51 13 == 0#13)),s) = _
    rw [hz 51 _ (by decide)]; rfl
  · change (Except.ok ((x.extractLsb' 52 12 == 0#12)),s) = _
    rw [hz 52 _ (by decide)]; rfl
  · change (Except.ok (strictAnd (x.extractLsb' 46 15 == 0#15) (x.extractLsb' 63 1 == 0#1)),s) = _
    rw [hz 46 _ (by decide),hz 63 _ (by decide)]; rfl
  · change (Except.ok (strictAnd (x.extractLsb' 47 14 == 0#14) (x.extractLsb' 63 1 == 0#1)),s) = _
    rw [hz 47 _ (by decide),hz 63 _ (by decide)]; rfl
  · change (Except.ok (strictAnd (x.extractLsb' 48 13 == 0#13) (x.extractLsb' 63 1 == 0#1)),s) = _
    rw [hz 48 _ (by decide),hz 63 _ (by decide)]; rfl
  · change (Except.ok (strictAnd (x.extractLsb' 49 12 == 0#12) (x.extractLsb' 63 1 == 0#1)),s) = _
    rw [hz 49 _ (by decide),hz 63 _ (by decide)]; rfl
  · change (Except.ok (strictAnd (x.extractLsb' 50 11 == 0#11) (x.extractLsb' 63 1 == 0#1)),s) = _
    rw [hz 50 _ (by decide),hz 63 _ (by decide)]; rfl
  · change (Except.ok (strictAnd (x.extractLsb' 51 10 == 0#10) (x.extractLsb' 63 1 == 0#1)),s) = _
    rw [hz 51 _ (by decide),hz 63 _ (by decide)]; rfl
  · change (Except.ok (strictAnd (x.extractLsb' 52 9 == 0#9) (x.extractLsb' 63 1 == 0#1)),s) = _
    rw [hz 52 _ (by decide),hz 63 _ (by decide)]; rfl

private theorem decodeLegacy1_run_of_opcode22 [Bindings] {σ : Type} [PhysicalMemory σ]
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

private theorem decodeLegacy1Opcode22_run [Bindings] {σ : Type} [PhysicalMemory σ]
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

def transferInput (s : BusCpu) (length : Nat) : BusCpu :=
  withNextIP (afterFetches (beforeFetch s) (length + 1)) (BitVec.add s.RIP (BitVec.ofNat 64 length))

def afterWriteCr3 (s : BusCpu) (r : Addr) : BusCpu :=
  finishStep (finishDecoded false { transferInput s 3 with CR3 := r })

theorem mov_cr3 [inst : Bindings] [m : MemoryModel Uart.Bus] (s : BusCpu)
    (h : IRQ.Armed s) (mach : Walk.Machine inst s) (hcpl : s.CPL = 0)
    (vmx : s.VMX_Operation_Mode = .Outside_VMX_Operation)
    (valid : s.GPR[7].toNat < 2^38)
    (code : BytesAt s s.RIP [0x0f,0x22,0xdf]) (limit : s.RIP.toNat + 3 ≤ m.limit) :
    X86.Machine.step s =
      some (.next (afterWriteCr3 s (BitVec.and s.GPR[7] (BitVec.not 0xfe7#64)))) := by
  have hf := MemoryModel.modelReady_fetchReady (s := s) h.model
  let u2 := afterFetches (beforeFetch s) 2
  let u3 := afterFetches (beforeFetch s) 3
  let u4 := afterFetches (beforeFetch s) 4
  have f (k i : Nat) (hi : i < 3) := memFetch_run_of_bytesAt (beforeFetch s) k hf
    (bytes := [0x0f,0x22,0xdf]) code limit i hi (by omega)
  have hmode3 : In64BitMode u3 := in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hmode4 : In64BitMode u4 := in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  let ip := BitVec.add s.RIP 1#64
  have hdisp := decodeLegacy1_run_of_opcode22 u2 u3 ip (legacyContext s.DS) rfl hmode3
    (f 2 1 (by decide))
  have hdec22 := decodeLegacy1Opcode22_run u3 u4 ip (legacyContext s.DS) 0xdf#8 hmode4
    (by rw [show BitVec.add ip 1#64 = BitVec.add s.RIP 2#64 from BitVec.add_assoc s.RIP 1#64 1#64]
        exact f 3 2 (by decide))
  rw [show BitVec.add ip 2#64 = BitVec.add s.RIP 3#64 from BitVec.add_assoc s.RIP 1#64 2#64] at hdec22
  let rm := 7#3
  let src := s.GPR[7]
  let uNext := transferInput s 3
  have hcr3valid := valid_root mach.env uNext src valid
  have hpcide : s.CR4.PCIDE = 0#1 := by rw [mach.cr4]; rfl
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
  exact IRQ.Library.X86Proofs.step_none_legacy1 s _ h 0x22 [0xdf] (by decide)
    code limit hdisp (hmode4.of_cs_lma_eq rfl rfl)

theorem encoded_cr3 : Encoded 0x2074ec [0x0f,0x22,0xdf] := by decide +kernel

end Kernel.Proofs.Direct.Schedule
